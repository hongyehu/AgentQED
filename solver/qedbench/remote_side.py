#!/usr/bin/env python3
"""Compute side of an agent run: prepare a sandboxed run, then verify and record its
answer.  Called by qedbench.ai_tool (directly, or over SSH); stdlib only.

    python3 -m qedbench.remote_side prepare  --code codes/x.json --run-id ID [--threads N]
    python3 -m qedbench.remote_side finalize --run-id ID        (local timing JSON on stdin)
"""
import argparse
import json
import os
import re
import signal
import sys
import time
from pathlib import Path

from . import codes

ROOT = codes.ROOT
FORBIDDEN = re.compile(r"qedist|cssdist|yeon-lee", re.IGNORECASE)

README = """This directory is your sandbox.

  code.json   the CSS code: {"n", "hx", "hz"} (rows are lists of qubit indices)

Toolbox documentation:  cat $QD_TOOLS/README.md
Write your result to answer.json (see the task statement).
"""


README_BARE = """This directory is your sandbox.

  code.json   the CSS code: {"n", "hx", "hz"} (rows are lists of qubit indices)

Write your result to answer.json (see the task statement).
"""


README_KIT = """This directory is your sandbox.

  code.json   the CSS code: {"n", "hx", "hz"} (rows are lists of qubit indices)

Utilities (no solver):  cat $KIT/README.md
Deliverables: answer.json, structure.md, certify.sh (see the task statement).
"""


def prepare(args):
    doc = codes.load_code(ROOT / args.code)
    codes.check_code(doc)
    from .remote_exec import sandbox_kind
    sandbox = sandbox_kind({"sandbox_kind": getattr(args, "sandbox", None)})
    if sandbox == "landlock" and not (ROOT / "sandbox" / "llbox").exists():
        raise SystemExit("the Landlock sandbox is not built: run `python3 -m agentdist setup` first "
                         "(or choose --sandbox none on a machine without Landlock; see solver/README.md)")
    run = ROOT / "runs" / "ai" / args.run_id
    work = run / "work"
    work.mkdir(parents=True, exist_ok=False)
    (work / "code.json").write_text(json.dumps(codes.public_view(doc)))
    mode = "bare" if args.bare else args.mode
    (work / "README.txt").write_text({"bare": README_BARE, "kit": README_KIT}.get(mode, README))
    meta = {"run_id": args.run_id, "code_path": args.code, "code_id": codes.fingerprint(doc),
            "threads": args.threads, "max_command_s": args.max_command_s, "mode": mode, "bare": mode == "bare",
            "sandbox_kind": sandbox}
    library_index = None
    if getattr(args, "library", None):
        # earlier runs' notes and programs, minus anything learned on this very code
        from agentdist import library
        # (a run that continues an earlier run on this code keeps them: they are that run's own notes)
        library_index, meta["library_entries"] = library.make_view(
            ROOT / args.library, work / "library",
            hide_code_id=None if getattr(args, "continue_from", None) else meta["code_id"])
    # Published bounds on this exact code, if the code file carries an agent-visible block (see open_codes.py).
    published = doc["meta"].get("published")
    summary = None
    if published:
        (work / "published.json").write_text(json.dumps(published, indent=1))
        summary = {key: value for key, value in published.items() if key != "operators"}
        summary["operator_weights"] = {sector: len(support) for sector, support in (published.get("operators") or {}).items()}
        meta["published_given"] = {"d_lower": published.get("d_lower"), "d_upper": published.get("d_upper")}
    earlier = continue_from(args.continue_from, doc, meta, work) if getattr(args, "continue_from", None) else None
    (run / "meta.json").write_text(json.dumps(meta))
    print(json.dumps({**meta, "n": doc["n"], "hx_rows": len(doc["hx"]), "hz_rows": len(doc["hz"]),
                      "work_dir": str(work), "library_index": library_index, "published": summary,
                      "earlier": earlier}))


def continue_from(earlier_id, doc, meta, work):
    """Hand a new run the state an earlier run on the same code ended in.

    Writes earlier_run.json (bounds, the verified operator) and copies the earlier working
    directory to earlier_run/ (without its library copy).  The earlier run's memory entry is
    left visible in the library view by `prepare`.
    """
    import shutil
    source = ROOT / "runs" / "ai" / earlier_id
    earlier_meta = json.loads((source / "meta.json").read_text())
    if earlier_meta.get("code_id") != meta["code_id"]:
        raise SystemExit(f"{earlier_id} worked on a different code")
    answer = json.loads((source / "work" / "answer.json").read_text())
    support, sector = answer.get("witness_support"), str(answer.get("witness_sector") or "").upper()
    verdict = codes.Verifier(doc).check_witness(sector, support)
    if not verdict.get("ok"):
        raise SystemExit(f"the operator of {earlier_id} does not verify: {verdict}")
    state = {"run_id": earlier_id, "d_lower": answer.get("d_lower"), "d_upper": len(support),
             "witness_sector": sector, "witness_support": support, "method": answer.get("method"),
             "files": "earlier_run/"}
    (work / "earlier_run.json").write_text(json.dumps(state, indent=1))
    shutil.copytree(source / "work", work / "earlier_run", symlinks=True,
                    ignore=shutil.ignore_patterns("library", "__pycache__", ".tmp", ".cache", ".config", "_harness",
                                                  "code.json", "published.json"))
    meta["continued_from"] = {"run_id": earlier_id, "d_lower": state["d_lower"], "d_upper": state["d_upper"]}
    return {"run_id": earlier_id, "d_lower": state["d_lower"], "d_upper": state["d_upper"],
            "witness_sector": sector}


def audit_flags(run, audit):
    """Recount forbidden-pattern hits from the saved logs (ignores this repository's own path)."""
    from .remote_exec import forbidden
    hits = 0
    for entry in audit:
        texts = [entry.get("command") or ""]
        for ext in ("out", "err"):
            log = run / "logs" / f"{entry.get('seq', -1):04d}.{ext}"
            if entry.get("op") == "run" and log.exists():
                texts.append(log.read_text(errors="replace"))
        if entry.get("op") == "run":
            hits += any(forbidden(t) for t in texts)
        else:
            hits += bool(entry.get("forbidden_hit"))
    return hits


def read_mtx(path):
    """Rows of a binary MatrixMarket coordinate file as lists of zero-based column indices."""
    rows, shape = {}, None
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("%"):
            continue
        parts = line.split()
        if shape is None:
            shape = (int(parts[0]), int(parts[1]))
            continue
        i, j = int(parts[0]) - 1, int(parts[1]) - 1
        if len(parts) < 3 or int(float(parts[2])) % 2:
            rows.setdefault(i, set()).symmetric_difference_update({j})
    return shape, [sorted(rows.get(i, ())) for i in range(shape[0])]


def import_mtx(args):
    (mx, nx), hx = read_mtx(ROOT / args.hx)
    (mz, nz), hz = read_mtx(ROOT / args.hz)
    if nx != nz:
        raise SystemExit("hx and hz have different numbers of columns")
    doc = {"name": Path(args.out).stem, "n": nx, "hx": hx, "hz": hz, "meta": {"source": {"hx": args.hx, "hz": args.hz}}}
    if not codes.Verifier(doc).commutes():
        raise SystemExit("hx and hz do not commute: not a CSS code")
    codes.save_code(doc, ROOT / args.out)
    print(json.dumps({"written": args.out, "n": nx, "hx_rows": mx, "hz_rows": mz}))


def tool_evidence(run, code_id, even_truth=None):
    """Scan the sandbox logs for exhaustive-search results on the true code.

    Returns, per sector, the largest cutoff W for which the toolbox printed a
    completed exclusion (so d_sector >= W+1) and whether a sector exchange was
    verified.  Only output lines carrying this code's fingerprint count.
    """
    best = {}
    exchange = False
    even = dict(even_truth or {})
    for log in sorted((run / "logs").glob("*.out")):
        for line in log.read_text(errors="replace").splitlines():
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                item = json.loads(line)
            except json.JSONDecodeError:
                continue
            if not isinstance(item, dict) or item.get("code_id") != code_id:
                continue
            for proof in [item] + [e for e in item.get("exclusions") or [] if e.get("code_id") == code_id]:
                if proof.get("status") == "EXCLUDED" and proof.get("sector") in ("X", "Z"):
                    best[proof["sector"]] = max(best.get(proof["sector"], 0), int(proof["cutoff"]))
                if proof.get("status") == "OPTIMAL" and proof.get("sector") in ("X", "Z"):
                    best[proof["sector"]] = max(best.get(proof["sector"], 0), int(proof["weight"]) - 1)
            if item.get("sector_exchange") is True:
                exchange = True
            if isinstance(item.get("even_weight_only"), dict):
                even.update(item["even_weight_only"])
            for sector, data in (item.get("sectors") or {}).items():
                if isinstance(data, dict) and data.get("even_only"):
                    even[sector] = True
    # d_sector >= W+1 after excluding through W; an even-weight-only sector rounds up to even.
    lower = {s: best[s] + 1 + ((best[s] + 1) % 2 if even.get(s) else 0) for s in best}
    if exchange and lower:
        both = max(lower.values())
        lower = {"X": both, "Z": both}
    return {"excluded_through": best, "sector_exchange_verified": exchange, "even_weight_only": even,
            "lower": min(lower["X"], lower["Z"]) if len(lower) == 2 else None, "sector_lower": lower}


def finalize(args):
    record = build_record(args.run_id, json.loads(sys.stdin.read() or "{}"))
    if not args.no_record:
        codes.append_record(record)
    print(json.dumps(record))


def refinalize(args):
    """Re-verify a finished run with the current checking logic and replace its stored record."""
    run = ROOT / "runs" / "ai" / args.run_id
    old = json.loads((run / "record.json").read_text())
    local = {"timing": old.get("timing"), "agent": old.get("agent"),
             "audit": {key: (old.get("audit") or {}).get(key) for key in ("local_exec_events", "agent_exit")},
             "config": {k: v for k, v in (old.get("config") or {}).items() if k not in ("threads", "toolbox", "sandbox")}}
    record = build_record(args.run_id, local)
    record["recorded_utc"] = old.get("recorded_utc")
    record["reverified"] = True
    (run / "record.json").write_text(json.dumps(record, indent=1))
    store = ROOT / "results" / "records.jsonl"
    if store.exists():
        lines = [json.loads(line) for line in store.read_text().splitlines() if line.strip()]
        lines = [record if line.get("run_id") == args.run_id else line for line in lines]
        store.write_text("".join(json.dumps(line) + "\n" for line in lines))
    print(json.dumps(record))


def build_record(run_id, local):
    run = ROOT / "runs" / "ai" / run_id
    meta = json.loads((run / "meta.json").read_text())
    doc = codes.load_code(ROOT / meta["code_path"])
    verifier = codes.Verifier(doc)

    pending = run / "current.json"
    if pending.exists():  # the agent was stopped while a command was still running
        state = json.loads(pending.read_text())
        try:
            os.killpg(state["pgid"], signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        with open(run / "audit.jsonl", "a") as handle:
            handle.write(json.dumps({"seq": state["seq"], "op": "run", "epoch": state["epoch"], "exit_code": -9,
                                     "wall_s": round(time.time() - state["epoch"], 3), "cpu_s": None,
                                     "command": state["command"], "killed_at_budget": True}) + "\n")
        pending.unlink(missing_ok=True)
    audit = []
    if (run / "audit.jsonl").exists():
        audit = [json.loads(line) for line in (run / "audit.jsonl").read_text().splitlines() if line.strip()]
    commands = [a for a in audit if a.get("op") == "run"]
    compute_s = sum(a.get("wall_s") or 0.0 for a in commands)
    cpu_s = sum(a.get("cpu_s") or 0.0 for a in commands)

    answer, problems = None, []
    path = run / "work" / "answer.json"
    if path.exists():
        try:
            answer = json.loads(path.read_text())
        except json.JSONDecodeError as error:
            problems.append(f"answer.json is not valid JSON: {error}")
    else:
        problems.append("no answer.json was written")

    result = {"d": None, "d_lower": None, "d_upper": None, "exact": False, "best_guess": None,
              "claimed": None, "method": None}
    verification = None
    ones = (1 << doc["n"]) - 1
    even_truth = {"Z": verifier.echelon("x").reduce(ones) == 0, "X": verifier.echelon("z").reduce(ones) == 0}
    evidence = tool_evidence(run, meta["code_id"], even_truth) if (run / "logs").exists() else None
    if isinstance(answer, dict):
        result["claimed"] = {key: answer.get(key) for key in ("d_upper", "d_lower", "certified", "best_guess")}
        result["method"] = answer.get("method")
        result["best_guess"] = answer.get("best_guess")
        verification = verifier.check_witness(answer.get("witness_sector"), answer.get("witness_support") or [])
        if verification["ok"]:
            result["d_upper"] = verification["weight"]  # only a verified witness counts
            result["witness_sector"] = str(answer.get("witness_sector") or "").upper()
            if answer.get("d_upper") != verification["weight"]:
                problems.append("claimed d_upper differs from the weight of the supplied witness")
        else:
            problems.append(f"witness rejected: {verification['reason']}")
        lower = answer.get("d_lower")
        if isinstance(lower, int) and lower >= 1:
            result["d_lower"] = lower
        if (result["d_upper"] is not None and result["d_lower"] == result["d_upper"]
                and answer.get("certified") is True):
            result["d"], result["exact"] = result["d_upper"], True
        if result["d_upper"] is not None and result["d_lower"] is not None and result["d_lower"] > result["d_upper"]:
            problems.append("claimed lower bound exceeds the verified upper bound")
            result["d"], result["exact"] = None, False
    result["lower_bound_evidence"] = evidence
    if evidence is not None and result["d_lower"] is not None:
        result["lower_bound_backed_by_tool_logs"] = (evidence["lower"] is not None
                                                     and evidence["lower"] >= result["d_lower"])

    if (local.get("audit") or {}).get("agent_error"):
        problems.append(f"agent error: {local['audit']['agent_error']}")
    known = doc.get("meta", {}).get("known") or {}
    agreement = None
    if known.get("d") is not None:
        agreement = {"known_d": known["d"], "d_matches": result["d"] == known["d"] if result["d"] else None,
                     "best_guess_matches": result["best_guess"] == known["d"],
                     "upper_matches": result["d_upper"] == known["d"]}

    timing = dict(local.get("timing") or {})
    # Remote compute is measured on this host; it overrides the bridge's copy.
    timing["compute_s"] = round(compute_s, 3)
    timing["compute_cpu_s"] = round(cpu_s, 3)
    if "model_s" in timing:
        timing["ai_time_s"] = round(timing["model_s"] + compute_s, 3)
    record = {
        "solver": "ai", "agent": local.get("agent"), "code": codes.code_summary(doc, meta["code_path"]),
        "result": result, "timing": timing, "verification": verification, "agreement": agreement,
        "problems": problems,
        "audit": {"tool_calls": len(audit), "commands": len(commands),
                  "forbidden_hits": audit_flags(run, audit),
                  "timed_out_commands": sum(1 for a in commands if a.get("exit_code") == -9),
                  "local_exec_events": (local.get("audit") or {}).get("local_exec_events"),
                  "agent_exit": (local.get("audit") or {}).get("agent_exit")},
        "config": {"threads": meta["threads"], "sandbox": meta.get("mode") or ("bare" if meta.get("bare") else "toolbox"),
                   "isolation": meta.get("sandbox_kind", "landlock"),
                   **(local.get("config") or {})},
        "run_id": run_id, "run_dir": f"runs/ai/{run_id}",
    }
    (run / "record.json").write_text(json.dumps(record, indent=1))
    return record


def main(argv=None):
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("--code", required=True, help="path relative to the repository root")
    p.add_argument("--run-id", required=True)
    p.add_argument("--threads", type=int, default=32)
    p.add_argument("--max-command-s", type=float, default=7200)
    p.add_argument("--bare", action="store_true", help="no qd toolbox in the sandbox: matrices, Python and g++ only")
    p.add_argument("--library", help="memory directory (absolute, or relative to the root) to copy into the working directory")
    p.add_argument("--sandbox", choices=["landlock", "none"], help="how the agent's commands are isolated (default: "
                   "landlock on Linux, none elsewhere)")
    p.add_argument("--continue-from", help="earlier run id on the same code: start from its bounds, files and memory")
    p.add_argument("--mode", choices=["toolbox", "kit", "bare"], default="toolbox",
                   help="what the sandbox exposes: the full qd toolbox, the analysis kit only, or nothing")
    p = sub.add_parser("finalize")
    p.add_argument("--run-id", required=True)
    p.add_argument("--no-record", action="store_true")
    p = sub.add_parser("refinalize")
    p.add_argument("--run-id", required=True)
    p = sub.add_parser("import-mtx")
    p.add_argument("--hx", required=True)
    p.add_argument("--hz", required=True)
    p.add_argument("--out", required=True)
    args = parser.parse_args(argv)
    {"prepare": prepare, "finalize": finalize, "refinalize": refinalize, "import-mtx": import_mtx}[args.command](args)


if __name__ == "__main__":
    main()
