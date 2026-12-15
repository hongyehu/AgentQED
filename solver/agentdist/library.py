"""The memory: what earlier runs learned, handed to later runs.

Every solve can end with the agent writing `memory/NOTE.md` (how to recognise the code
family, what worked, measured speeds, limits) and `memory/tools/` (the programs worth
keeping).  After the run and its checks, `harvest()` files that as one entry:

    <memory>/entries/<NNNN_name>/entry.json   provenance and outcome (written by the harness)
                                /NOTE.md      the agent's note
                                /tools/...    the agent's programs (text files only)

`<memory>/entries/` is the latest memory; entries are numbered in the order they were
learned and are never edited afterwards.  Right after filing an entry, `snapshot()`
freezes a full copy of the memory as it then stands:

    <memory>/history/after-<NNNN_name>/entries/...   the whole memory after that code
                                      /MANIFEST.json  every file with its SHA-256
    <memory>/HISTORY.md                               what each code added (regenerated)

Before the next solve, `make_view()` copies the latest entries into the new run's working
directory as `library/` with an `INDEX.md`, leaving out entries that came from the very
same code (same check matrices), so that re-solving a code never recalls its own answer.
The more codes the solver has seen, the more a new run starts from.

Which memory: `--memory DIR` on the command line, else $AGENTDIST_MEMORY, else the
`memory/` folder next to `solver/` (the memory left by the paper's 30 codes), else
`solver/library/`.

    python3 -m agentdist memory              # list the entries
    python3 -m agentdist memory --index      # print the index a new run would see
    python3 -m agentdist memory --history    # print what each code added
    python3 -m agentdist memory --rebuild    # create missing snapshots and HISTORY.md

No solver ships with the package: everything under `entries/` was written by agent runs.
"""
import difflib
import hashlib
import json
import os
import re
import shutil
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def default_memory():
    """$AGENTDIST_MEMORY, else <release>/memory (next to solver/), else solver/library."""
    if os.environ.get("AGENTDIST_MEMORY"):
        return Path(os.environ["AGENTDIST_MEMORY"]).expanduser().resolve()
    beside = ROOT.parent / "memory"
    return beside if (beside / "entries").is_dir() else ROOT / "library"


LIBRARY = default_memory()
MAX_FILE_BYTES = 200_000
MAX_TOTAL_BYTES = 2_000_000
MAX_FILES = 40
TEXT_SUFFIXES = {".py", ".cpp", ".cc", ".c", ".h", ".hpp", ".sh", ".md", ".txt", ".json", ".rs", ".jl", ".mk", ""}


def load_entries(library=LIBRARY):
    entries = []
    for path in sorted((Path(library) / "entries").glob("*/entry.json")):
        try:
            entry = json.loads(path.read_text())
        except json.JSONDecodeError:
            continue
        entry["dir"] = path.parent
        entries.append(entry)
    return entries


def section(note, title):
    """Text under a markdown heading whose title starts with `title` (case-insensitive), or ''."""
    lines, out, inside = note.splitlines(), [], False
    for line in lines:
        heading = re.match(r"^#{1,4}\s*(.+?)\s*$", line)
        if heading:
            if inside:
                break
            inside = heading.group(1).lower().startswith(title.lower())
            continue
        if inside:
            out.append(line)
    return "\n".join(out).strip()


def outcome_text(entry):
    result = entry.get("result") or {}
    if result.get("exact"):
        answer = f"d = {result.get('d')} proven"
    else:
        answer = f"{result.get('d_lower')} <= d <= {result.get('d_upper')} (not closed)"
    minutes = entry.get("ai_time_s")
    took = f" in {minutes / 60:.0f} min" if minutes else ""
    return f"{answer}{took}; lower bound: {entry.get('trust') or 'not checked'}"


def index_text(entries):
    if not entries:
        return "The library is empty: no earlier case has been recorded yet.\n"
    blocks = ["# Library of earlier cases", "",
              "Each entry was written by an agent run on ANOTHER code. Full notes: `library/entries/<id>/NOTE.md`; "
              "programs: `library/entries/<id>/tools/`.", ""]
    for entry in entries:
        note_path = Path(entry["dir"]) / "NOTE.md"
        note = note_path.read_text(errors="replace") if note_path.exists() else ""
        recognise = section(note, "Recognise") or "\n".join(note.splitlines()[:10])
        code = entry.get("code") or {}
        tools = entry.get("tools") or []
        blocks += [f"## {entry['id']}",
                   f"- code: n = {code.get('n')}, {code.get('x_checks')} X-checks, {code.get('z_checks')} Z-checks, "
                   f"check weights {code.get('check_weights')}",
                   f"- outcome: {outcome_text(entry)}",
                   f"- programs kept: {', '.join(tools) if tools else 'none'}",
                   "- recognise it by:", ""]
        blocks += ["  " + line for line in recognise.splitlines()[:14]]
        blocks.append("")
    return "\n".join(blocks) + "\n"


def make_view(library, destination, hide_code_id=None):
    """Copy the entries a run may see into its working directory; returns (index text, entry ids)."""
    entries = [e for e in load_entries(library) if not hide_code_id or (e.get("code") or {}).get("id") != hide_code_id]
    destination = Path(destination)
    (destination / "entries").mkdir(parents=True, exist_ok=True)
    copied = []
    for entry in entries:
        target = destination / "entries" / entry["id"]
        shutil.copytree(entry["dir"], target, ignore=shutil.ignore_patterns("entry.json", "__pycache__"))
        copied.append({**entry, "dir": target})
    text = index_text(copied)
    (destination / "INDEX.md").write_text(text)
    return text, [entry["id"] for entry in entries]


def collect_tools(source, target):
    """Copy an agent's `memory/tools` tree (text sources only, size-capped); returns relative names."""
    kept, total = [], 0
    if not source.is_dir():
        return kept
    for path in sorted(p for p in source.rglob("*") if p.is_file()):
        size = path.stat().st_size
        if path.suffix.lower() not in TEXT_SUFFIXES or size > MAX_FILE_BYTES or len(kept) >= MAX_FILES:
            continue
        if total + size > MAX_TOTAL_BYTES:
            break
        try:
            text = path.read_text()
        except UnicodeDecodeError:
            continue  # binaries are never stored
        relative = path.relative_to(source)
        (target / relative).parent.mkdir(parents=True, exist_ok=True)
        (target / relative).write_text(text)
        kept.append(str(relative))
        total += size
    return kept


def harvest(record, work, library=LIBRARY, code_facts=None):
    """File what a finished run wants remembered.  Returns the new entry id, or None if nothing was kept."""
    work, library = Path(work), Path(library)
    validation = record.get("validation") or {}
    trust = validation.get("trust")
    note_path = work / "memory" / "NOTE.md"
    result = record.get("result") or {}
    if note_path.exists() and note_path.read_text(errors="replace").strip():
        note, written_by = note_path.read_text(errors="replace"), "agent"
    else:  # the agent ran out of time before writing its note: keep what it did leave
        structure = work / "structure.md"
        if not structure.exists():
            return None
        note = ("# Note assembled by the harness (the agent left no memory/NOTE.md)\n\n## Recognise it by\n\n"
                + structure.read_text(errors="replace").strip() + "\n\n## What was done\n\n"
                + str(result.get("method") or "no account") + "\n")
        written_by = "harness, from structure.md and the agent's method statement"
    (library / "entries").mkdir(parents=True, exist_ok=True)
    number = 1 + max([int(p.name.split("_")[0]) for p in (library / "entries").iterdir()
                      if p.is_dir() and p.name.split("_")[0].isdigit()] or [0])
    code = record.get("code") or {}
    entry_id = f"{number:04d}_{re.sub(r'[^A-Za-z0-9.-]+', '-', str(code.get('name') or 'code'))[:40]}"
    target = library / "entries" / entry_id
    target.mkdir()
    tools = []
    if trust == "checks-failed":
        note = ("> WARNING (harness): the search program of this run FAILED the independent checks "
                "(planted controls or reference comparison). Its programs were not kept; treat the ideas with care.\n\n"
                + note)
    else:
        tools = collect_tools(work / "memory" / "tools", target / "tools")
    (target / "NOTE.md").write_text(note)
    timing = record.get("timing") or {}
    entry = {"id": entry_id, "created": time.strftime("%Y-%m-%d %H:%M"), "run_id": record.get("run_id"),
             "code": {"name": code.get("name"), "id": code.get("id"), "n": code.get("n"), **(code_facts or {})},
             "result": {key: result.get(key) for key in ("d", "d_lower", "d_upper", "exact")},
             "witness_verified": bool((record.get("verification") or {}).get("ok")),
             "trust": trust, "ai_time_s": timing.get("ai_time_s"),
             "agent": record.get("agent"), "threads": (record.get("config") or {}).get("threads"),
             "library_entries_seen": (record.get("config") or {}).get("library_entries"),
             "note_written_by": written_by, "tools": tools}
    (target / "entry.json").write_text(json.dumps(entry, indent=1))
    snapshot(library, entry_id)
    return entry_id


# ---------------------------------------------------------------------------
# history: the memory as it stood after each code
# ---------------------------------------------------------------------------
def entry_files(entry_dir):
    return sorted(str(p.relative_to(entry_dir)) for p in Path(entry_dir).rglob("*")
                  if p.is_file() and "__pycache__" not in p.parts)


def snapshot(library=LIBRARY, entry_id=None):
    """Freeze the memory up to and including `entry_id` (default: the newest entry).  Never overwrites."""
    library = Path(library)
    entries = load_entries(library)
    if not entries:
        return None
    ids = [entry["id"] for entry in entries]
    entry_id = entry_id or ids[-1]
    included = entries[:ids.index(entry_id) + 1]
    target = library / "history" / f"after-{entry_id}"
    if not target.exists():
        files = {}
        for entry in included:
            shutil.copytree(entry["dir"], target / "entries" / entry["id"], ignore=shutil.ignore_patterns("__pycache__"))
            for name in entry_files(entry["dir"]):
                data = (Path(entry["dir"]) / name).read_bytes()
                files[f"entries/{entry['id']}/{name}"] = {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
        last = included[-1]
        manifest = {"after_entry": entry_id, "run_id": last.get("run_id"), "entry_created": last.get("created"),
                    "entries": [entry["id"] for entry in included], "files": files}
        (target / "MANIFEST.json").write_text(json.dumps(manifest, indent=1) + "\n")
    (library / "HISTORY.md").write_text(history_text(entries))
    return target


def compare_tool(entry, name, earlier):
    """How a kept program relates to earlier entries: new, identical to one, or changed from the latest namesake."""
    text = (Path(entry["dir"]) / "tools" / name).read_text(errors="replace")
    lines = text.count("\n") + (not text.endswith("\n") and bool(text))
    for old in reversed(earlier):
        path = Path(old["dir"]) / "tools" / name
        if not path.is_file():
            continue
        before = path.read_text(errors="replace")
        if before == text:
            return lines, f"identical to `{old['id']}`"
        diff = list(difflib.unified_diff(before.splitlines(), text.splitlines(), lineterm="", n=0))
        added = sum(1 for d in diff if d.startswith("+") and not d.startswith("+++"))
        removed = sum(1 for d in diff if d.startswith("-") and not d.startswith("---"))
        return lines, f"changed from `{old['id']}`: +{added} / -{removed} lines"
    return lines, "new"


def history_text(entries):
    timed = any(entry.get("ai_time_s") for entry in entries)
    out = ["# What each code added to the memory", "",
           "Generated by `agentdist/library.py` from `entries/`; do not edit. One section per code, in the order the",
           "codes were solved. Entries are never edited, so the memory after entry k is entries 1..k; runs filed by",
           "this solver also freeze a copy in `history/after-<entry>/`.", "",
           "| # | Entry | Code | Result |" + (" Agent time |" if timed else "") + " Entries the run could use | Programs kept |",
           "|---|---|---|---|" + ("---|" if timed else "") + "---|---|"]
    for number, entry in enumerate(entries, 1):
        code, seen = entry.get("code") or {}, entry.get("library_entries_seen")
        result = entry.get("result") or {}
        answer = f"d = {result.get('d')}" if result.get("exact") else f"{result.get('d_lower')} <= d <= {result.get('d_upper')}"
        minutes = (f" {entry['ai_time_s'] / 60:.1f} min |" if entry.get("ai_time_s") else " - |") if timed else ""
        out.append(f"| {number} | `{entry['id']}` | n = {code.get('n')} | {answer} |{minutes} "
                   f"{len(seen) if seen is not None else '-'} | {len(entry.get('tools') or [])} |")
    for position, entry in enumerate(entries):
        code = entry.get("code") or {}
        note_path = Path(entry["dir"]) / "NOTE.md"
        note = note_path.read_text(errors="replace") if note_path.exists() else ""
        title = next((line.lstrip("# ").strip() for line in note.splitlines() if line.startswith("#")), "")
        if title.lower().startswith("recognise"):  # the note starts with its sections: quote its first statement
            title = next((line.strip(" -*") for line in section(note, "Recognise").splitlines() if line.strip()), "")
        title = title if len(title) <= 160 else title[:157] + "..."
        seen = entry.get("library_entries_seen")
        out += ["", f"## after `{entry['id']}`", "",
                f"- Memory after this entry: {position + 1} entr{'y' if position == 0 else 'ies'}"
                + (f" (snapshot `history/after-{entry['id']}/`)" if (Path(entry["dir"]).parent.parent / "history"
                                                                      / f"after-{entry['id']}").is_dir() else "")]
        if entry.get("run_id"):
            out.append(f"- Run: `{entry.get('run_id')}`, filed {entry.get('created')}")
        out += [f"- Code: {code.get('name')} (id {code.get('id')}), n = {code.get('n')}, {code.get('x_checks')} X-checks, "
                f"{code.get('z_checks')} Z-checks, check weights {code.get('check_weights')}",
                f"- Outcome: {outcome_text(entry)}",
                f"- Entries this run could use: {', '.join(f'`{s}`' for s in seen) if seen else 'none'}",
                f"- Note ({len(note.splitlines())} lines, written by {entry.get('note_written_by')}): {title}"]
        tools = entry.get("tools") or []
        if tools:
            out += ["", "| Program added | Lines | Relation to earlier entries |", "|---|---|---|"]
            for name in tools:
                lines, relation = compare_tool(entry, name, entries[:position])
                out.append(f"| `{name}` | {lines} | {relation} |")
        else:
            out.append("- Programs added: none")
    return "\n".join(out) + "\n"


def main(argv=None):
    import argparse

    parser = argparse.ArgumentParser(prog="agentdist library", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--index", action="store_true", help="print the index a new run would see")
    parser.add_argument("--history", action="store_true", help="print what each code added")
    parser.add_argument("--rebuild", action="store_true", help="create missing snapshots and regenerate HISTORY.md")
    parser.add_argument("--memory", help="memory folder (default: see the module docstring)")
    args = parser.parse_args(argv)
    library = Path(args.memory).expanduser().resolve() if args.memory else LIBRARY
    entries = load_entries(library)
    print(f"memory: {library}", file=__import__("sys").stderr)
    if args.rebuild:
        for entry in entries:
            print(snapshot(library, entry["id"]))
        return 0
    if args.history:
        print(history_text(entries))
        return 0
    if args.index:
        print(index_text(entries))
        return 0
    for entry in entries:
        print(f"{entry['id']:44s} n={(entry.get('code') or {}).get('n'):<6} {outcome_text(entry)}; "
              f"{len(entry.get('tools') or [])} programs")
    if not entries:
        print("(empty)")
    return 0
