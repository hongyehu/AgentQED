#!/usr/bin/env python3
"""agentdist — a language-model agent that works out the distance of a quantum CSS code.

    python3 -m agentdist solve code.json                       # code file {"n", "hx", "hz"} (rows = qubit lists)
    python3 -m agentdist solve --hx HX --hz HZ                 # two check-matrix files: .mtx, .alist, .npy,
                                                               #   dense 0/1 .txt/.csv, or a dense .json matrix
    options: --agent codex|claude|selftest  --model M  --effort E  --budget MIN (60)  --threads N
             --memory DIR | --no-memory  --no-learn  --known-lower L --known-upper U  --attempts K
             --validate full|quick|off  --sandbox landlock|none  --continue-from RUN_ID  --name LABEL
    python3 -m agentdist setup                                  # build the sandbox, environment and tools
    python3 -m agentdist doctor                                 # check the installation
    python3 -m agentdist selftest                               # end-to-end test without a language model
    python3 -m agentdist memory [--index|--history]             # what earlier runs left for later ones
    python3 -m agentdist playbook                               # the instructions the agent receives

What happens in a solve
  1. The code is placed in a fresh sandbox on the compute side (this machine, or $AGENTDIST_HOST over SSH)
     with a kit of analysis utilities (no distance solver; agentkit/README.md) and a copy of the memory.
  2. The agent (Codex CLI or Claude Code) follows the playbook in agentdist/playbook.py: consult the memory,
     structure first, upper bound from the structure, a lower-bound search designed for this code, self-checks.
     Its own shell is disabled; every command runs in the sandbox through three MCP tools.
  3. Its witness is verified independently, and its own search program (`certify.sh`) is re-run on planted
     controls and against a reference engine at small weights.
  4. A report and all artefacts land in runs/agentdist/<run>/.
  5. The note and programs the agent chose to keep are filed in the memory as a new entry, and the next
     solve starts with them (library.py).  Entries learned on a code are never shown to a new run on that code.

Time is reported as thinking + compute; SSH transit and CLI start-up are excluded, and so is the
validation in step 3.
"""
import argparse
import json
import os
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import types
from pathlib import Path

from qedbench import ai_tool, config, transport

from . import inputs, library, playbook

ROOT = config.ROOT
TRUST_TEXT = {
    "verified": "verified — the lower bound is also covered by the independent reference engine",
    "self-certified": "self-certified — the agent's program passed every check, but its lower bound goes beyond "
                      "what the reference engine covered in its time cap",
    "checks-failed": "CHECKS FAILED — do not rely on the lower bound",
    "no-certifier": "no certifier delivered — the lower bound could not be checked",
    None: "not validated",
}


def claim_text(validation):
    """One clause on whether the harness itself re-ran the delivered certifier at the claimed cutoff."""
    reproduced, claim = validation.get("claim_reproduced"), validation.get("claim") or {}
    if reproduced is None:
        return ""
    runs = ", ".join(f"{sector}: {entry.get('status') or entry.get('note')} in {entry.get('seconds')} s"
                     for sector, entry in sorted(claim.items()))
    if reproduced:
        return f"; the harness re-ran the delivered certifier at the claimed cutoff and it excluded again ({runs})"
    return f"; the harness could NOT reproduce the claimed exclusion with the delivered certifier ({runs})"


def remote(command, stdin=None, timeout=7200):
    proc = transport.shell(command, stdin=stdin, timeout=timeout, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"command failed on the compute side: {proc.stderr.strip()[-1500:]}")
    return proc.stdout


# ---------------------------------------------------------------------------
# input
# ---------------------------------------------------------------------------
def prepare_input(args):
    """Read the code (any supported format), attach known bounds, write it as a code file; return its local path."""
    if args.code and (args.hx or args.hz):
        raise SystemExit("give either a code file or --hx and --hz, not both")
    if args.code:
        doc = inputs.load_code_file(args.code)
    elif args.hx and args.hz:
        doc = inputs.code_from_files(args.hx, args.hz, name=args.name)
    else:
        raise SystemExit("give a code file (JSON with n, hx, hz), or --hx and --hz check-matrix files")
    if args.name:
        doc["name"] = args.name
    if args.known_lower is not None or args.known_upper is not None:
        block = dict((doc.get("meta") or {}).get("published") or {})
        block.update({key: value for key, value in inputs.published_meta(args.known_lower, args.known_upper).items()
                      if value is not None and key != "operators"})
        block.setdefault("operators", {})
        doc.setdefault("meta", {})["published"] = block
    if len(doc["hx"]) * len(doc["hz"]) <= 4 * 10 ** 8 and not inputs.commutes(doc):
        raise SystemExit("hx·hzᵀ ≠ 0 over GF(2): these two check matrices do not define a CSS code "
                         "(check that rows are stabilizer generators and that columns are qubits)")
    name = "".join(c if c.isalnum() or c in "-_." else "-" for c in str(doc.get("name") or "code"))[:60]
    doc["name"] = name
    if args.code and Path(args.code).resolve().parent == (ROOT / "codes" / "uploads").resolve():
        return Path(args.code)
    return inputs.write_code(doc, ROOT / "codes" / "uploads" / f"{name}.json")


def memory_dir(args):
    if args.no_memory:
        return None
    return Path(args.memory).expanduser().resolve() if args.memory else library.LIBRARY


def push_memory(memory):
    """Make the memory visible on the compute side; returns the --library argument for remote_side prepare."""
    (memory / "entries").mkdir(parents=True, exist_ok=True)
    if config.LOCAL:
        return str(memory)
    transport.push_dir(memory, "library", delete=True, excludes=("__pycache__", "history"))
    return "library"


def code_facts(run_id):
    """Row counts and check weights of the code a run worked on (for the memory index)."""
    out = remote(f"{shlex.quote(transport.python())} -c \"import json; d = json.load(open('runs/ai/{run_id}/work/code.json')); "
                 "print(json.dumps({'x_checks': len(d['hx']), 'z_checks': len(d['hz']), 'check_weights': "
                 "sorted({len(r) for r in d['hx']} | {len(r) for r in d['hz']})}))\"")
    return json.loads(out.strip().splitlines()[-1])


def earlier_run(run_id):
    """Result and time of the run that a continuation starts from (from its local record)."""
    record = json.loads((ROOT / "runs" / "agentdist" / run_id / "record.json").read_text())
    earlier = record.get("timing_total") or record["timing"]  # a continuation of a continuation adds up
    return {"run_id": run_id, "d_lower": record["result"].get("d_lower"), "d_upper": record["result"].get("d_upper"),
            "library_entry": record.get("library_entry"),
            "timing": {key: earlier.get(key) for key in ("ai_time_s", "model_s", "compute_s")}}


def attempt(args, code, index):
    memory = memory_dir(args)
    library_arg = push_memory(memory) if memory else None
    model, effort = ai_tool.DEFAULTS.get(args.agent, (None, None))
    run_args = types.SimpleNamespace(
        code=code, agent=args.agent, model=args.model or model, effort=args.effort or effort, threads=args.threads,
        time_limit=args.budget * 60.0, max_command_s=min(args.budget * 60.0, 3600.0), sandbox=args.sandbox,
        no_record=False, verbose=args.verbose, mode="kit", prompt_builder=playbook.build,
        protocol="agentdist playbook v2 (memory)" if memory else "agentdist playbook v1",
        prepare_extra=(f" --library {shlex.quote(library_arg)}" if library_arg else "") +
                      (f" --continue-from {shlex.quote(args.continue_from)}" if args.continue_from else ""))
    record = ai_tool.run(run_args)
    if args.continue_from:
        record["continued_from"] = earlier_run(args.continue_from)
        record["timing_total"] = {
            key: round((record["timing"].get(key) or 0.0) + (record["continued_from"]["timing"].get(key) or 0.0), 3)
            for key in ("ai_time_s", "model_s", "compute_s")}
    if args.validate != "off":
        caps = {"full": (600, 900, 120, 3600), "quick": (180, 240, 30, 0)}[args.validate]
        print(f"[{record['run_id']}] validating the agent's search program ...", file=sys.stderr)
        out = remote(f".venv-ai/bin/python -m qedbench.validate_run --run-id {record['run_id']} "
                     f"--control-timeout {caps[0]} --certify-timeout {caps[1]} --reference-seconds {caps[2]} "
                     f"--claim-timeout {caps[3]} --threads {args.threads}",
                     timeout=7200 + 2 * caps[3])
        record["validation"] = json.loads(out.strip().splitlines()[-1])
    local_dir = ROOT / "runs" / "agentdist" / record["run_id"]
    (local_dir / "work").mkdir(parents=True, exist_ok=True)
    transport.pull_dir(f"runs/ai/{record['run_id']}/work", local_dir / "work",
                       extra=["--max-size=2m", "--exclude", ".tmp", "--exclude", ".cache", "--exclude", ".config",
                              "--exclude", "_harness", "--exclude", "code.json", "--exclude", "__pycache__",
                              "--exclude", "/library", "--exclude", "/earlier_run"])
    if memory and not args.no_learn:
        try:
            record["library_entry"] = library.harvest(record, local_dir / "work", library=memory,
                                                      code_facts=code_facts(record["run_id"]))
        except Exception as error:  # a failed harvest must not lose the run
            record["library_entry"] = None
            print(f"[{record['run_id']}] could not file the run in the memory: {error}", file=sys.stderr)
    record["memory_dir"] = str(memory) if memory else None
    (local_dir / "record.json").write_text(json.dumps(record, indent=1))
    (local_dir / "report.md").write_text(report(record, local_dir, index))
    return record, local_dir


def rank(record):
    """Higher is better: trustworthy exact answers first, then tighter intervals, then speed."""
    result, trust = record["result"], (record.get("validation") or {}).get("trust")
    lower, upper = result.get("d_lower") or 0, result.get("d_upper")
    width = (upper - lower) if upper is not None else 10 ** 6
    return (trust != "checks-failed", bool(result.get("exact")), trust == "verified", -width, lower,
            -(record["timing"].get("ai_time_s") or 0))


def reference_verdict(record):
    """Compare the agent's answer with the distance stored with the code (hidden from the agent), if any."""
    known = (record["code"].get("known") or {})
    if known.get("d") is None:
        return published_interval_verdict(record, known)
    result, d = record["result"], known["d"]
    lower, upper = result.get("d_lower"), result.get("d_upper")
    if result.get("exact"):
        verdict = "matches" if result.get("d") == d else "DISAGREES"
    elif lower is not None and upper is not None and lower <= d <= upper:
        verdict = "is an interval that contains it"
    else:
        verdict = "DISAGREES"
    return {"d": d, "verdict": verdict, "source": known.get("source")}


def interval_text(low, high):
    """'24 <= d <= 32', or 'd <= 32 (no lower bound published)' when the literature has only an upper bound."""
    return f"{low} <= d <= {high}" if low is not None else f"d <= {high} (no lower bound published)"


def published_interval_verdict(record, known):
    """For a code whose distance is open: how the agent's answer relates to the published bounds."""
    low, high = known.get("d_lower"), known.get("d_upper")
    if low is None and high is None:
        return None
    result = record["result"]
    lower, upper = result.get("d_lower"), result.get("d_upper")
    sector = known.get("lower_sector")      # set when the published lower bound covers one sector only
    below, above = upper is not None and low is not None and upper < low, lower is not None and high is not None and lower > high
    if below and sector and str(result.get("witness_sector") or "").upper() != sector and not above:
        verdict = (f"has an operator lighter than the published lower bound, of the type that bound does not cover "
                   f"(the publication bounds {sector}-type operators only)")
    elif below or above:
        verdict = "CONTRADICTS the published bounds"
    elif result.get("exact"):
        verdict = "would settle the open distance, if its lower bound holds"
    elif low is None and not (upper is not None and high is not None and upper < high):
        verdict = (f"gives the lower bound {lower}, where none was published" if lower is not None and lower > 1
                   else "does not improve on the published bounds")
    elif (lower is not None and low is not None and lower > low) or (upper is not None and high is not None and upper < high):
        verdict = "narrows the published interval"
    else:
        verdict = "does not improve on the published bounds"
    return {"d": None, "published": [low, high], "verdict": verdict, "source": known.get("source")}


def minutes(seconds):
    return "-" if seconds is None else f"{seconds / 60:.1f} min"


def agent_text(agent):
    if agent.get("backend") == "selftest":
        return "selftest (scripted, no language model)"
    return f"{agent.get('backend')}: {agent.get('model') or 'CLI default model'}" + (
        f" ({agent.get('effort')})" if agent.get("effort") else "")


def report(record, local_dir, index):
    result, timing, code = record["result"], record["timing"], record["code"]
    validation = record.get("validation") or {}
    trust = validation.get("trust")
    if result.get("exact"):
        headline = f"d = {result['d']}"
    else:
        headline = f"{result.get('d_lower', '?')} ≤ d ≤ {result.get('d_upper', '?')} (best guess {result.get('best_guess')})"
    witness = record.get("verification") or {}
    reference = reference_verdict(record)
    lines = [f"# Distance report — {code.get('name')}", "",
             f"**{headline}**", "",
             "| | |", "|---|---|",
             f"| Code | n = {code.get('n')}, id `{code.get('id')}`, `{code.get('path')}` |",
             f"| Agent | {agent_text(record['agent'])}, attempt {index}, {record['config'].get('threads')} cores |",
             f"| Upper bound | {result.get('d_upper')} — witness "
             f"{'verified independently' if witness.get('ok') else 'NOT verified: ' + str(witness.get('reason'))} |",
             f"| Lower bound | {result.get('d_lower')} — {TRUST_TEXT.get(trust, trust)}{claim_text(validation)} |",
             f"| Time | {minutes(timing.get('ai_time_s'))} = thinking {minutes(timing.get('model_s'))} + compute "
             f"{minutes(timing.get('compute_s'))} ({(timing.get('compute_cpu_s') or 0) / 3600:.1f} core-hours); "
             f"excluded: transmission {timing.get('transmission_s')} s, start-up {timing.get('startup_s')} s |",
             f"| Run | `{record['run_id']}` |", ""]
    given = record["config"].get("published_given")
    if given:
        lines[-2:-2] = [f"| Published bounds | given to the agent: {interval_text(given.get('d_lower'), given.get('d_upper'))} "
                        f"(with the lightest published operators, if any) |"]
    earlier, total = record.get("continued_from"), record.get("timing_total")
    if earlier:
        lines[-2:-2] = [f"| Continued from | run `{earlier['run_id']}`, which ended at {earlier['d_lower']} <= d <= "
                        f"{earlier['d_upper']} after {minutes(earlier['timing'].get('ai_time_s'))}; the agent started "
                        f"from its bounds, files and memory entry `{earlier.get('library_entry')}` |",
                        f"| Total time, both runs | {minutes(total.get('ai_time_s'))} = thinking "
                        f"{minutes(total.get('model_s'))} + compute {minutes(total.get('compute_s'))} |"]
    seen = record["config"].get("library_entries")
    if seen is not None:
        lines[-2:-2] = [f"| Memory | started with {len(seen)} earlier case(s): {', '.join(seen) or 'none'}; "
                        f"this run was filed as `{record.get('library_entry')}` in `{record.get('memory_dir')}` |"]
    if reference:
        stated = (f"d = {reference['d']}" if reference.get("d") is not None else
                  f"distance open, published bounds {interval_text(*reference['published'])}")
        lines[-2:-2] = [f"| Reference | {stated}, never shown to the agent ({reference['source']}) — "
                        f"the agent's answer {reference['verdict']} |"]
    if record.get("problems"):
        lines += ["**Problems:** " + "; ".join(record["problems"]), ""]
    if validation:
        lines += ["## Checks on the agent's search program", ""]
        if validation.get("certifier") == "missing":
            lines += ["The agent delivered no `certify.sh`, so its lower bound rests on its own account.", ""]
        else:
            lines += ["| Check | Sector | Expected | Got | Seconds | Result |", "|---|---|---|---|---|---|"]
            for sector, c in (validation.get("controls") or {}).items():
                if "skipped" in c:
                    lines.append(f"| planted control | {sector} | — | skipped: {c['skipped']} | | |")
                else:
                    lines.append(f"| planted control | {sector} | witness of weight ≤ {c['planted_weight']} | "
                                 f"{c.get('status')} | {c.get('seconds')} | {'pass' if c.get('passed') else 'FAIL'} |")
            for sector, c in (validation.get("reference") or {}).items():
                if "skipped" in c:
                    lines.append(f"| reference engine | {sector} | — | skipped: {c['skipped']} | | |")
                else:
                    lines.append(f"| reference engine, cutoff {c['cutoff']} | {sector} | {c['reference_status']} | "
                                 f"{c.get('certifier_status')} | {c.get('seconds')} | "
                                 f"{'pass' if c.get('agree') else 'FAIL'} |")
            lines += ["", f"Lower bound established independently by the reference engine within its time cap: "
                          f"{validation.get('independent_lower')}.", ""]
    if result.get("method"):
        lines += ["## Method (agent's account)", "", str(result["method"]), ""]
    structure = local_dir / "work" / "structure.md"
    if structure.exists():
        lines += ["## Structure found by the agent", "", structure.read_text().strip(), ""]
    lines += ["## Files", "", f"- agent's programs and notes: `{(local_dir / 'work').relative_to(ROOT)}/`",
              f"- full record: `{(local_dir / 'record.json').relative_to(ROOT)}`",
              f"- everything on the compute side ({transport.describe()}): `{record['run_dir']}/`", ""]
    return "\n".join(lines)


def solve(args):
    local_code = prepare_input(args)
    code = ai_tool.ensure_remote_code(str(local_code))
    attempts = []
    for index in range(1, args.attempts + 1):
        print(f"== attempt {index}/{args.attempts} on {code} with {args.agent}", file=sys.stderr)
        attempts.append(attempt(args, code, index))
    best_record, best_dir = max(attempts, key=lambda pair: rank(pair[0]))
    summary = {
        "code": best_record["code"]["name"], "n": best_record["code"]["n"],
        "answer": {k: best_record["result"].get(k) for k in ("d", "d_lower", "d_upper", "exact", "best_guess")},
        "witness": {"sector": best_record["result"].get("witness_sector"),
                    "verified": bool((best_record.get("verification") or {}).get("ok"))},
        "trust": (best_record.get("validation") or {}).get("trust"),
        "reference": {k: v for k, v in (reference_verdict(best_record) or {}).items() if k != "source"} or None,
        "time": {k: best_record["timing"].get(k) for k in ("ai_time_s", "model_s", "compute_s")},
        "continued_from": best_record.get("continued_from"),
        "time_total": best_record.get("timing_total"),
        "report": str(best_dir / "report.md"),
        "memory": {"dir": best_record.get("memory_dir"), "seen": best_record["config"].get("library_entries"),
                   "filed_as": best_record.get("library_entry")},
        "problems": best_record.get("problems"),
        "attempts": [{"run_id": r["run_id"], "d_lower": r["result"].get("d_lower"), "d_upper": r["result"].get("d_upper"),
                      "exact": r["result"].get("exact"), "trust": (r.get("validation") or {}).get("trust"),
                      "ai_time_s": r["timing"].get("ai_time_s")} for r, _ in attempts],
    }
    print(json.dumps(summary, indent=1))
    return summary


# ---------------------------------------------------------------------------
# Python API
# ---------------------------------------------------------------------------
def solve_code(hx=None, hz=None, code=None, *, agent="codex", model=None, effort=None, budget_min=60.0, threads=None,
               name="code", supports=False, known_lower=None, known_upper=None, memory=None, use_memory=True,
               learn=True, validate="full", sandbox=None, attempts=1, verbose=False):
    """Solve one code from Python and return the summary dict that the command line prints.

    hx, hz: the two check matrices — lists of 0/1 rows, NumPy arrays or SciPy sparse matrices (columns are
    qubits), or lists of supports with supports=True.  Or code=path to a code file / check-matrix pair (hx, hz
    as file paths).  Everything else as on the command line (see `python3 -m agentdist solve --help`).
    """
    args = types.SimpleNamespace(code=None, hx=None, hz=None, name=name, agent=agent, model=model, effort=effort,
                                 budget=float(budget_min), threads=threads or config.DEFAULT_THREADS,
                                 attempts=attempts, validate=validate, continue_from=None, sandbox=sandbox,
                                 memory=str(memory) if memory else None, no_memory=not use_memory,
                                 no_learn=not learn, known_lower=known_lower, known_upper=known_upper,
                                 verbose=verbose)
    if code is not None:
        args.code = str(code)
    elif isinstance(hx, (str, os.PathLike)) and isinstance(hz, (str, os.PathLike)):
        args.hx, args.hz = str(hx), str(hz)
    else:
        doc = inputs.code_from_matrices(hx, hz, name=name, supports=supports)
        safe = "".join(c if c.isalnum() or c in "-_." else "-" for c in name)[:60]
        args.code = str(inputs.write_code(doc, ROOT / "codes" / "uploads" / f"{safe}.json"))
    return solve(args)


# ---------------------------------------------------------------------------
# setup, doctor, selftest
# ---------------------------------------------------------------------------
def setup(args):
    if config.LOCAL:
        return subprocess.run(["bash", str(ROOT / "scripts" / "setup.sh")]).returncode
    root = config.require_remote_root()
    print(f"mirroring {ROOT} to {config.REMOTE_HOST}:{root} ...", file=sys.stderr)
    transport.push_dir(ROOT, ".", delete=False,
                       excludes=("__pycache__", "*.pyc", ".venv*", "/runs", "/results", "/codes/uploads",
                                 "/aitools/bin", "/sandbox/llbox", "/agentkit/lib", "/agentkit/bin", ".DS_Store"))
    return transport.shell("bash scripts/setup.sh", check=False, capture=False).returncode


DOCTOR = r"""
import json, os, platform, subprocess, sys
from pathlib import Path
root = Path('.').resolve()
out = {'platform': platform.platform(), 'python': sys.version.split()[0], 'cpus': os.cpu_count()}
llbox = root / 'sandbox' / 'llbox'
if llbox.exists():
    probe = subprocess.run([str(llbox), '--ro', '/usr', '--ro', '/bin', '--ro', '/lib', '--ro', '/lib64', '--', '/bin/true'],
                           capture_output=True, text=True)
    out['landlock'] = 'works' if probe.returncode == 0 else 'fails: ' + probe.stderr.strip()[:200]
else:
    out['landlock'] = 'not built' + ('' if sys.platform.startswith('linux') else ' (not Linux: use --sandbox none)')
venv = root / '.venv-ai' / 'bin' / 'python'
if venv.exists():
    probe = subprocess.run([str(venv), '-c', 'import numpy, scipy, networkx, galois, numba; print("ok")'],
                           capture_output=True, text=True)
    out['agent_python'] = 'ok' if probe.stdout.strip() == 'ok' else 'packages missing: ' + probe.stderr.strip()[-200:]
else:
    out['agent_python'] = 'missing (run setup)'
out['reference_engine'] = 'ok' if (root / 'aitools' / 'bin' / 'qd_exact').exists() else 'missing (run setup)'
out['kit'] = 'ok' if (root / 'agentkit' / 'bin' / 'kit').exists() else 'missing (run setup)'
out['compilers'] = {c: bool(subprocess.run(['bash', '-c', 'command -v ' + c], capture_output=True).returncode == 0)
                    for c in ('gcc', 'g++', 'make', 'rsync')}
print(json.dumps(out))
"""


def doctor(args):
    report_lines = [f"compute side: {transport.describe()}"]
    ok = True
    try:
        out = remote(f"{shlex.quote(transport.python())} -c {shlex.quote(DOCTOR)}", timeout=300)
        facts = json.loads(out.strip().splitlines()[-1])
        for key, value in facts.items():
            report_lines.append(f"  {key}: {value}")
        sandbox = args.sandbox or config.SANDBOX or ("landlock" if facts["platform"].startswith("Linux") else "none")
        report_lines.append(f"  sandbox that runs will use: {sandbox}")
        if sandbox == "landlock" and facts.get("landlock") != "works":
            ok = False
            report_lines.append("  -> the Landlock sandbox does not work here: run setup, or see solver/README.md")
        if facts.get("agent_python") != "ok" or facts.get("reference_engine") != "ok" or facts.get("kit") != "ok":
            ok = False
            report_lines.append("  -> run `python3 -m agentdist setup`")
    except Exception as error:
        ok = False
        report_lines.append(f"  cannot reach the compute side: {error}")
    report_lines.append(f"driver: {platform.platform()}, python {platform.python_version()}")
    for agent in ("codex", "claude"):
        path = shutil.which(agent)
        version = ""
        if path:
            probe = subprocess.run([agent, "--version"], capture_output=True, text=True)
            version = (probe.stdout or probe.stderr).strip().splitlines()[0] if (probe.stdout or probe.stderr) else ""
        report_lines.append(f"  agent {agent}: {version or 'found' if path else 'not installed'}")
    memory = library.LIBRARY
    entries = library.load_entries(memory)
    report_lines.append(f"memory: {memory} ({len(entries)} entries)")
    print("\n".join(report_lines))
    print("OK" if ok else "PROBLEMS FOUND")
    return 0 if ok else 1


def selftest(args):
    """Solve the Steane code with the scripted agent, on a throw-away copy of the memory, and check everything."""
    scratch = Path(tempfile.mkdtemp(prefix="selftest-memory-", dir=ROOT / "runs")) if (ROOT / "runs").is_dir() else \
        Path(tempfile.mkdtemp(prefix="agentdist-selftest-memory-"))
    source = library.LIBRARY
    if (source / "entries").is_dir():
        shutil.copytree(source / "entries", scratch / "entries")
    solve_args = types.SimpleNamespace(
        code=str(ROOT / "examples" / "steane" / "steane.json"), hx=None, hz=None, name="steane-selftest",
        agent="selftest", model=None, effort=None, budget=5.0, threads=args.threads or min(4, os.cpu_count() or 4),
        attempts=1, validate="quick", continue_from=None, sandbox=args.sandbox, memory=str(scratch), no_memory=False,
        no_learn=False, known_lower=None, known_upper=None, verbose=args.verbose)
    summary = solve(solve_args)
    checks = {
        "agent finished and answered": summary["answer"].get("d_upper") is not None,
        "distance of the Steane code is 3": summary["answer"].get("d") == 3 and summary["answer"].get("exact"),
        "witness verified by the harness": summary["witness"]["verified"],
        "search program passed the checks": summary["trust"] in ("verified", "self-certified"),
        "memory was given to the agent": summary["memory"]["seen"] is not None,
        "memory was updated": bool(summary["memory"]["filed_as"]),
    }
    print()
    for name, passed in checks.items():
        print(f"  {'PASS' if passed else 'FAIL'}  {name}")
    passed = all(checks.values())
    print(f"\nself-test {'PASSED' if passed else 'FAILED'}; report: {summary['report']}")
    if passed:
        shutil.rmtree(scratch, ignore_errors=True)
    else:
        print(f"memory copy kept for inspection: {scratch}")
    return 0 if passed else 1


# ---------------------------------------------------------------------------
def add_solve_options(p):
    p.add_argument("--agent", choices=sorted(ai_tool.BACKENDS), default=os.environ.get("AGENTDIST_AGENT", "codex"),
                   help="agent CLI: codex (default; the paper's runs) or claude; selftest = scripted, no model")
    p.add_argument("--model", help="model name (default: codex gpt-6.2-astra, claude claude-fable-5-2)")
    p.add_argument("--effort", help="reasoning effort, e.g. low|medium|high|xhigh (default xhigh)")
    p.add_argument("--budget", type=float, default=60.0, help="minutes before the agent is stopped (default 60)")
    p.add_argument("--threads", type=int, default=config.DEFAULT_THREADS,
                   help=f"CPU cores the agent's programs may use (default {config.DEFAULT_THREADS})")
    p.add_argument("--sandbox", choices=["landlock", "none"],
                   help="isolation of the agent's commands (default: landlock on Linux, none elsewhere)")


def main(argv=None):
    parser = argparse.ArgumentParser(prog="agentdist", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("solve", help="find the distance of a CSS code")
    p.add_argument("code", nargs="?", help="code file: JSON with n, hx, hz (rows list the qubits of each check)")
    p.add_argument("--hx", help="H_X check-matrix file (.mtx, .alist, .npy, .json, or dense 0/1 text)")
    p.add_argument("--hz", help="H_Z check-matrix file (same formats)")
    p.add_argument("--name", help="label for the code (default: file name)")
    add_solve_options(p)
    p.add_argument("--memory", help="memory folder to read and update (default: ../memory, the paper's memory)")
    p.add_argument("--no-memory", action="store_true", help="solve from scratch and record nothing")
    p.add_argument("--no-learn", action="store_true", help="use the memory but do not add this run to it")
    p.add_argument("--known-lower", type=int, help="a known lower bound on d, handed to the agent")
    p.add_argument("--known-upper", type=int, help="a known upper bound on d, handed to the agent")
    p.add_argument("--attempts", type=int, default=1, help="independent attempts; the best one is reported")
    p.add_argument("--validate", choices=["full", "quick", "off"], default="full",
                   help="re-run the agent's search on planted controls and against the reference engine")
    p.add_argument("--continue-from", metavar="RUN_ID",
                   help="continue an earlier run on the same code from its bounds, files and memory entry")
    p.add_argument("-v", "--verbose", action="store_true")
    p = sub.add_parser("selftest", help="end-to-end test of the installation with a scripted agent (no model)")
    p.add_argument("--threads", type=int)
    p.add_argument("--sandbox", choices=["landlock", "none"])
    p.add_argument("-v", "--verbose", action="store_true")
    sub.add_parser("setup", help="build the sandbox, the agent's Python environment and the native tools")
    p = sub.add_parser("doctor", help="check the installation")
    p.add_argument("--sandbox", choices=["landlock", "none"])
    sub.add_parser("playbook", help="print the instructions the agent receives")
    for name in ("memory", "library"):
        p = sub.add_parser(name, help="list what earlier runs left for later ones" if name == "memory" else argparse.SUPPRESS)
        p.add_argument("--index", action="store_true", help="print the index a new run would see")
        p.add_argument("--history", action="store_true", help="print what each code added to the memory")
        p.add_argument("--rebuild", action="store_true", help="create missing snapshots and regenerate HISTORY.md")
        p.add_argument("--memory", help="memory folder")
    args = parser.parse_args(argv)
    if args.command == "playbook":
        print(playbook.build({"n": "<n>", "hx_rows": "<mx>", "hz_rows": "<mz>",
                              "library_index": library.index_text(library.load_entries())}, 48, 3600, 3600))
        return 0
    if args.command in ("memory", "library"):
        flags = [flag for flag in ("--index", "--history", "--rebuild") if getattr(args, flag[2:])]
        return library.main(flags + (["--memory", args.memory] if args.memory else []))
    if args.command == "setup":
        return setup(args)
    if args.command == "doctor":
        return doctor(args)
    if args.command == "selftest":
        return selftest(args)
    summary = solve(args)
    return 0 if summary["answer"].get("d_upper") is not None else 1


if __name__ == "__main__":
    sys.exit(main())
