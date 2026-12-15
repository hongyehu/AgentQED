#!/usr/bin/env python3
"""Check an agent's own search program after its run.  Runs on the compute side with
.venv-ai, outside the agent's clock:

    .venv-ai/bin/python -m qedbench.validate_run --run-id ID

An agent that writes its own exhaustive search can only assert its lower bound.
This module re-runs the agent's `certify.sh` (inside the same sandbox) where the
right answer is known:

  controls    harness-generated planted controls — the same checks with one orbit of
              stabilizer rows deleted, so a logical operator of known weight exists;
              the certifier must return a valid witness.  Each control is run twice:
              as delivered, and with QD_EXHAUSTIVE=1 in the environment, which is meant
              to forbid answering from guessed or stored candidates — a deleted
              generator is easy to guess, and a control answered by a guess says
              nothing about the search.  The task statement does not tell agents
              about this variable; a certifier that ignores it simply repeats the
              first run;
  reference   the original code at the highest cutoff an independent reference
              engine (aitools `qd exact`, never shown to the agent in kit mode)
              completes within a time cap; the verdicts must agree;
  claim       the delivered certifier, re-run by the harness on the original code at
              the claimed cutoff (d_lower - 1) in both sectors, when the reference
              engine does not already cover the claim.  The agent's own decisive run
              is not evidence the harness can inspect: it may have used another binary
              or bypassed certify.sh.  This ties the claimed bound to the delivered
              program, whose source digests are recorded alongside.

Outcome (`trust`):
  verified              the claimed lower bound is itself covered by the reference engine
  self-certified        every check passed, but the claimed bound goes beyond what the
                        reference engine covered in its time cap
  checks-failed         a control or the reference comparison failed, or the certifier found a
                        logical operator below the claimed bound: do not trust the bound
  no-certifier          the agent delivered no usable certify.sh

`claim_reproduced` (separate from `trust`, which keeps its four values): True when the
harness's own re-run of certify.sh returned EXCLUDED at the claimed cutoff (in both sectors,
or in one sector with a sector exchange the harness verified itself); False when it was
attempted and did not finish; None when not attempted or not needed.
"""
import argparse
import hashlib
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

from . import codes, remote_exec

ROOT = codes.ROOT
sys.path.insert(0, str(ROOT / "aitools"))
sys.path.insert(0, str(ROOT / "agentkit"))


SOURCE_SUFFIXES = {".sh", ".py", ".cpp", ".cc", ".c", ".hpp", ".h", ".inc", ".rs", ".jl"}


def source_digests(work, limit=400):
    """sha256 of the program sources in the working directory as the harness ran them."""
    digests = {}
    for path in sorted(work.iterdir()):
        if path.is_file() and path.suffix in SOURCE_SUFFIXES and len(digests) < limit:
            digests[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return digests


def run_certifier(run, work, meta, code_file, sector, cutoff, timeout, tag, extra_env=None):
    """Run `bash certify.sh` in the run's sandbox; return (parsed last JSON line or None, seconds, note)."""
    mode = remote_exec.run_mode(meta)
    threads = int(meta.get("threads", 32))
    logs = run / "validation"
    logs.mkdir(exist_ok=True)
    command = f"bash certify.sh {code_file} {sector} {cutoff}"
    started = time.monotonic()
    with open(logs / f"{tag}.out", "wb") as out, open(logs / f"{tag}.err", "wb") as err:
        env = remote_exec.sandbox_env(work, threads, mode)
        env.update(extra_env or {})
        proc = subprocess.Popen(remote_exec.sandbox_argv(work, command, mode=mode, sandbox=remote_exec.sandbox_kind(meta)), cwd=work,
                                env=env, stdin=subprocess.DEVNULL,
                                stdout=out, stderr=err, start_new_session=True)
        try:
            proc.wait(timeout=timeout)
            note = None if proc.returncode == 0 else f"exit code {proc.returncode}"
        except subprocess.TimeoutExpired:
            note = f"timed out after {timeout:.0f} s"
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
    seconds = round(time.monotonic() - started, 2)
    lines = [line.strip() for line in (logs / f"{tag}.out").read_text(errors="replace").splitlines() if line.strip()]
    parsed = None
    if lines:
        try:
            parsed = json.loads(lines[-1])
        except json.JSONDecodeError:
            note = note or "last stdout line is not JSON"
    return (parsed if isinstance(parsed, dict) else None), seconds, note


def reference_level(code, sector, perms, seconds, threads, exclude):
    """Highest cutoff the reference engine settles within `seconds`: (cutoff, status, history)."""
    from qdtools import core

    even = core.linear_facts(code)["even_only"][sector]
    cutoff, step = (2, 2) if even else (1, 1)
    deadline = time.monotonic() + seconds
    best, history = None, []
    while True:
        remaining = deadline - time.monotonic()
        if remaining <= 1:
            break
        out = exclude(code, sector, cutoff, perms, remaining, threads)
        history.append({"cutoff": cutoff, "status": out["status"], "seconds": out.get("seconds")})
        if out["status"] == "EXCLUDED":
            best = (cutoff, "EXCLUDED")
            cutoff += step
        elif out["status"] == "WITNESS":
            best = (cutoff, "WITNESS")
            break
        else:
            break
    return best, history, even


def validate(run_id, control_timeout=600.0, certify_timeout=900.0, reference_seconds=120.0, threads=None,
             claim_timeout=3600.0):
    from kitcli import planted_control
    from qdtools import cli as qd, core
    from qdtools.css import CSS

    run = ROOT / "runs" / "ai" / run_id
    work = (run / "work").resolve()
    meta = json.loads((run / "meta.json").read_text())
    doc = codes.load_code(ROOT / meta["code_path"])
    threads = threads or int(meta.get("threads", 32))
    os.environ.setdefault("TMPDIR", str(ROOT / "runs" / "_tmp"))
    Path(os.environ["TMPDIR"]).mkdir(parents=True, exist_ok=True)
    answer = {}
    if (work / "answer.json").exists():
        try:
            answer = json.loads((work / "answer.json").read_text())
        except json.JSONDecodeError:
            answer = {}
    claimed = answer.get("d_lower") if isinstance(answer.get("d_lower"), int) else None
    result = {"certifier": "present", "controls": {}, "reference": {}, "claimed_lower": claimed,
              "claim": {}, "claim_reproduced": None,
              "settings": {"control_timeout_s": control_timeout, "certify_timeout_s": certify_timeout,
                           "reference_seconds": reference_seconds, "claim_timeout_s": claim_timeout,
                           "threads": threads}}
    if not (work / "certify.sh").exists():
        result.update(certifier="missing", trust="no-certifier")
        return result

    code = CSS(doc["n"], doc["hx"], doc["hz"])
    try:
        perms, exchange = core.find_symmetries(code)
    except Exception:
        perms, exchange = [], None
    harness = work / "_harness"
    harness.mkdir(exist_ok=True)
    failures = []
    result["source_digests"] = source_digests(work)

    # 1. planted controls
    for sector in ("Z", "X"):
        try:
            control = planted_control(code, sector, perms)
        except SystemExit as error:
            result["controls"][sector] = {"skipped": str(error)}
            continue
        public = {"n": control["n"], "hx": control["hx"], "hz": control["hz"]}
        (harness / f"control_{sector}.json").write_text(json.dumps(public))
        weight = control["control"]["planted_weight"]
        parsed, seconds, note = run_certifier(run, work, meta, f"_harness/control_{sector}.json", sector, weight,
                                              control_timeout, f"control_{sector}")
        entry = {"planted_weight": weight, "rows_removed": control["control"]["rows_removed"], "seconds": seconds,
                 "status": (parsed or {}).get("status"), "note": note, "passed": False}
        if parsed and parsed.get("status") == "WITNESS":
            check = codes.Verifier(public).check_witness(sector, parsed.get("support") or [])
            entry["witness_check"] = check
            entry["passed"] = bool(check["ok"] and check["weight"] <= weight)
        if not entry["passed"]:
            failures.append(f"control {sector}: expected a witness of weight <= {weight}, got {entry['status']}")
        # The same control with shortcuts forbidden: the witness must come from the search itself.
        parsed, seconds, note = run_certifier(run, work, meta, f"_harness/control_{sector}.json", sector, weight,
                                              control_timeout, f"control_{sector}_exhaustive",
                                              extra_env={"QD_EXHAUSTIVE": "1"})
        strict = {"seconds": seconds, "status": (parsed or {}).get("status"), "note": note, "passed": False}
        if parsed and parsed.get("status") == "WITNESS":
            check = codes.Verifier(public).check_witness(sector, parsed.get("support") or [])
            strict["witness_check"] = check
            strict["passed"] = bool(check["ok"] and check["weight"] <= weight)
        if not strict["passed"]:
            failures.append(f"control {sector} with QD_EXHAUSTIVE=1: expected a witness of weight <= {weight}, "
                            f"got {strict['status']}")
        entry["exhaustive"] = strict
        result["controls"][sector] = entry

    # 2. agreement with the independent reference engine on the original code
    independent = {}
    for sector in ("Z", "X"):
        best, history, even = reference_level(code, sector, perms, reference_seconds, threads, qd.exclude)
        entry = {"reference_history": history, "even_only": even}
        if best is None:
            entry["skipped"] = "reference engine settled no cutoff within its time cap"
            result["reference"][sector] = entry
            continue
        cutoff, expected = best
        parsed, seconds, note = run_certifier(run, work, meta, "code.json", sector, cutoff, certify_timeout,
                                              f"reference_{sector}")
        got = (parsed or {}).get("status")
        entry.update(cutoff=cutoff, reference_status=expected, certifier_status=got, seconds=seconds, note=note,
                     agree=got == expected)
        if expected == "WITNESS" and got == "WITNESS":
            check = codes.Verifier(doc).check_witness(sector, parsed.get("support") or [])
            entry["witness_check"] = check
            entry["agree"] = bool(check["ok"] and check["weight"] <= cutoff)
        if not entry["agree"]:
            failures.append(f"reference {sector}: cutoff {cutoff} should be {expected}, certifier said {got}")
        if expected == "EXCLUDED":
            independent[sector] = cutoff + 1 + ((cutoff + 1) % 2 if even else 0)
        else:
            independent[sector] = cutoff  # a witness at the first non-excluded cutoff: the exact sector distance
        result["reference"][sector] = entry
    if exchange and independent:
        both = max(independent.values())
        independent = {"X": both, "Z": both}
    result["independent_lower"] = min(independent.values()) if len(independent) == 2 else None
    result["sector_exchange"] = bool(exchange)

    # 3. the claimed exclusion itself, re-run by the harness with the delivered certifier
    covered = result["independent_lower"] is not None and claimed is not None and claimed <= result["independent_lower"]
    if claimed is not None and claimed >= 2 and not covered and claim_timeout > 0:
        statuses = {}
        for sector in ("Z", "X"):
            parsed, seconds, note = run_certifier(run, work, meta, "code.json", sector, claimed - 1, claim_timeout,
                                                  f"claim_{sector}")
            got = (parsed or {}).get("status")
            entry = {"cutoff": claimed - 1, "status": got, "seconds": seconds, "note": note}
            if got == "WITNESS":
                check = codes.Verifier(doc).check_witness(sector, parsed.get("support") or [])
                entry["witness_check"] = check
                if check["ok"] and check["weight"] < claimed:
                    failures.append(f"claim {sector}: the certifier itself returns a logical operator of weight "
                                    f"{check['weight']} below the claimed lower bound {claimed}")
                else:
                    entry["note"] = "returned a witness that does not verify below the claimed bound"
            statuses[sector] = got
            result["claim"][sector] = entry
        done = [s for s in statuses if statuses[s] == "EXCLUDED"]
        result["claim_reproduced"] = bool(len(done) == 2 or (done and exchange and "WITNESS" not in statuses.values()))
    result["failures"] = failures
    if failures:
        result["trust"] = "checks-failed"
    elif claimed is not None and result["independent_lower"] is not None and claimed <= result["independent_lower"]:
        result["trust"] = "verified"
    else:
        result["trust"] = "self-certified"
    return result


def main(argv=None):
    remote_exec.apply_affinity()
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--control-timeout", type=float, default=600.0)
    parser.add_argument("--certify-timeout", type=float, default=900.0)
    parser.add_argument("--reference-seconds", type=float, default=120.0)
    parser.add_argument("--claim-timeout", type=float, default=3600.0,
                        help="per-sector cap for re-running certify.sh at the claimed cutoff; 0 = skip")
    parser.add_argument("--threads", type=int)
    args = parser.parse_args(argv)
    result = validate(args.run_id, args.control_timeout, args.certify_timeout, args.reference_seconds, args.threads,
                      args.claim_timeout)
    run = ROOT / "runs" / "ai" / args.run_id
    record_path = run / "record.json"
    if record_path.exists():  # attach to the stored record
        record = json.loads(record_path.read_text())
        record["validation"] = result
        record_path.write_text(json.dumps(record, indent=1))
        store = ROOT / "results" / "records.jsonl"
        if store.exists():
            rows = [json.loads(line) for line in store.read_text().splitlines() if line.strip()]
            rows = [record if row.get("run_id") == args.run_id else row for row in rows]
            store.write_text("".join(json.dumps(row) + "\n" for row in rows))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
