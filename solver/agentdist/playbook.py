"""The playbook: what the agent is told (the instructions used for the paper's runs).

It encodes what worked in the pilot run that seeded the memory: understand the structure
first, get the upper bound from that structure, replace the generic support-growing search
by one built for the specific code, measure before committing compute, and check your own
program.

The playbook itself stays general.  What is specific to a code family — the programs
earlier runs wrote, their pruning rules, their measured speeds — lives in the memory
(see library.py): each run is shown the index, can start from an earlier case's
programs, and ends by writing a note and tools for the runs after it.

    python3 -m agentdist playbook        # print it
"""

PLAYBOOK = """\
You are determining the minimum distance d of a quantum CSS stabilizer code, as fast as you can. Work autonomously:
nobody will answer questions.

## The problem
`code.json` in your working directory is {{"n": ..., "hx": [...], "hz": [...]}}: n qubits; each row of hx (hz) lists the
zero-based qubits of one X-type (Z-type) stabilizer generator, and hx·hzᵀ = 0 over GF(2).
This code has n = {n} qubits, {mx} X-checks and {mz} Z-checks.
- A Z-type logical operator is a support with zero syndrome on hx that is NOT in the row space of hz; d_Z is the
  minimum weight of one. X-type is the same with hx and hz exchanged (d_X). The distance is d = min(d_X, d_Z).
Your task is to discover and prove the best possible lower and upper bounds on d. Generic methods will not be fast
enough: design algorithms specialised to THIS code.

{published_section}{earlier_section}## Environment
- Your only tools are `run`, `write_file` and `read_file`. They act on a compute server inside your working
  directory; this is the only place you can compute. No network; nothing can be installed.
- Up to {threads} CPU cores (`$QD_THREADS`). Python 3 (numpy, scipy, sympy, networkx, igraph, python-sat, numba,
  galois, ldpc, highspy) and g++ (`-O3 -march=native -std=c++17 -pthread`, OpenMP available).
- Utilities — not a solver — are on PATH as `kit`: exact ranks and parameters, a structure report, symmetry
  detection, witness verification, quotient codes, plain-text export and planted controls. Read `$KIT/README.md` once.
  `$KIT/skeleton/search_skeleton.cpp` is scaffolding (file loading, nontriviality test, thread pool) with no search in it.
- Each `run` call blocks until its command exits (default timeout 600 s; pass `timeout_s` up to {max_command_s}).
  Background processes are killed when the call returns; only files persist.

{library_section}## Method — work through these phases in order
{phase0}
### Phase 1 — Understand the structure before any search (a few minutes)
Run `kit info code.json`, `kit structure code.json`, `kit sym code.json -o sym.json`, and look at the rows yourself.
Establish, as far as they apply:
- symmetries, their orders and orbits; whether an X<->Z exchange exists (then one sector suffices);
- whether each side's checks split into classes of pairwise disjoint checks that each cover every qubit once, and how
  checks of different classes meet;
- product / lift / block structure, and natural coordinates for qubits and checks (grids, fibres, quasi-cyclic shifts);
- girth and the short cycles of each Tanner graph; how X-checks and Z-checks overlap;
- parity facts (for example: every undetectable operator has even weight).
Write the findings to `structure.md` (10-30 lines). Everything after this depends on it.

### Phase 2 — Upper bound from the structure
Build light logical operators out of the structure instead of searching blindly: small closed configurations in the
coordinates (boxes, cycles) lifted through the fibres, pullbacks from quotient codes (`kit quotient`, `kit pullback`),
symmetric combinations. Verify each with `kit verify` and write `answer.json` at once; overwrite it whenever you improve.

### Phase 3 — Lower bound: a search designed for this code
Proving d >= L means showing that no nontrivial logical operator of weight < L exists in EITHER sector.
- Reformulate first. Use Phase 1 to replace "all supports of weight <= W" by a much smaller family of combinatorial
  objects. A pattern that works when the checks split into covering classes: cut the code along one class into slices;
  inside a slice every qubit joins exactly one check of each remaining class, so an undetectable support restricted to
  a slice is a simple object (a union of cycles in a small graph), and the class you cut along merely pairs up positions
  between slices. Then search over those objects — with exact precomputed tables (graph distances, adjacency masks) —
  rather than over qubit sets.
- A generic search that grows a support one qubit at a time along unsatisfied checks is what existing software already
  does well. Do not spend your budget on it; keep it only as an independent cross-check at small weights.
- Prune only with counting arguments you can prove, and write each as a one-line comment in the code. Useful ones:
  every unpaired / unsatisfied item needs at least one more qubit; additions that create new unpaired items cost double;
  a minimum-weight logical contains no smaller undetectable support; it meets any stabilizer generator in at most half
  of that generator's qubits; a symmetry lets you fix where the search starts.
- Use parity to skip weights, all cores (parallelise over starting points), and tight data structures.
- Measure before you commit. Run cutoffs in increasing order, log nodes and seconds, and extrapolate the growth
  factor. If the projected time for the cutoff you need exceeds what is left of your budget, improve the pruning first.
- Update `answer.json` after every completed cutoff.

### Phase 4 — Check your own search (required before you call a result certified)
1. Planted controls: `kit control code.json --sector S --sym sym.json -o control_S.json` writes the same code with
   some stabilizer rows deleted, so that a logical operator of the stated weight exists. Your search, run on the
   control with that cutoff, must report a witness. Do this for both sectors.
2. Cross-check: at small cutoffs your specialised search and a simple generic search must give the same verdicts.
3. Sanity: your search must never "exclude" a weight at which you hold a verified witness.

## Deliverables (in the working directory)
1. `answer.json` — write it as soon as you have any valid result; the last version counts:
   {{
     "d_upper": <int>,               // weight of the lightest nontrivial logical operator you found
     "witness_sector": "X" or "Z",
     "witness_support": [<int>...],  // verified independently after you finish
     "d_lower": <int>,               // largest L for which you have PROVEN d >= L
     "certified": <true|false>,      // true only if d_lower == d_upper, the lower bound is rigorous, and Phase 4 passed
     "best_guess": <int>,
     "method": "<2-4 sentences: the structure used, how the lower bound was proven, how the witness was found>"
   }}
2. `structure.md` — the Phase 1 findings.
3. `certify.sh` — `bash certify.sh <code.json> <X|Z> <cutoff>` runs your complete search for that sector through that
   weight and prints as its LAST stdout line either {{"status": "EXCLUDED"}} or
   {{"status": "WITNESS", "weight": w, "support": [...]}}. After you finish it will be re-run on `code.json` at small
   cutoffs and on planted-control files (same matrices, some stabilizer rows missing), so it must read the file it is
   given instead of hard-coding this instance, and rebuild whatever it derives from the file.
{memory_deliverable}
## Rules
- Do not use or look for existing distance-finding software such as the QEDist / cssdist package. It is not installed,
  and using it would invalidate the run.
- Only a completed exhaustive search (both sectors, or one sector plus a verified X<->Z exchange) or a rigorous
  argument counts for `d_lower`; an unfinished search proves nothing. If you cannot close the gap, report the honest
  interval and your best guess.
- You are being timed: thinking time plus compute time. Your budget is {budget_min} minutes and you will be stopped
  when it runs out. Be decisive and stop as soon as you are done; end with a short summary of the bounds, the
  structure you used, and anything that remains unproven.
"""


PUBLISHED_SECTION = """\
## What is already published about this code
Other authors have studied this exact code, and its exact distance is an open question. `published.json` in your
working directory holds what they reported:
- published lower bound: d >= {lower} ({lower_basis})
- published upper bound: d <= {upper} ({upper_basis})
- logical operators supplied with the publications, as zero-based supports under "operators": {operators}
{note}Use this to save time; the goal is to close or narrow the gap between {lower} and {upper}.
- Check a supplied operator with `kit verify` and take it as your first upper bound. Then look for lighter ones:
  published upper bounds often come from random sampling and can be far from tight.
- Do not climb through small weights. A completed search adds knowledge only once its cutoff reaches {lower} or
  more; use smaller cutoffs only to check your program and to measure how its cost grows.
- The published bounds were not verified by this harness. In `answer.json`, `d_lower` must still come from your own
  completed search or proof (a complete search at cutoff W covers every smaller weight, so starting high loses
  nothing) and `d_upper` from an operator you have verified. If you cannot reach the published lower bound, report
  what you did establish and say so.
- A logical operator lighter than {lower} would contradict the publication: verify it with `kit verify`, keep it,
  and report it prominently.

"""

PUBLISHED_SECTION_NO_LOWER = """\
## What is already published about this code
Other authors have studied this exact code, and its exact distance is an open question. `published.json` in your
working directory holds what they reported:
- published lower bound: none
- published upper bound: d <= {upper} ({upper_basis})
- logical operators supplied with the publications, as zero-based supports under "operators": {operators}
{note}Use this to save time; the goal is to establish a lower bound as close to {upper} as you can, and to find a
lighter operator if one exists.
- If an operator is supplied, check it with `kit verify` and take it as your first upper bound. If none is supplied,
  find your own: the published value is only a number until you hold an operator of that weight. Published upper
  bounds often come from random sampling and can be far from tight.
- No lower bound is published, so every completed cutoff is new knowledge. A complete search at cutoff W covers
  every smaller weight, so do not climb through small weights one at a time; use small cutoffs only to check your
  program and to measure how its cost grows.
- The published upper bound was not verified by this harness. In `answer.json`, `d_lower` must come from your own
  completed search or proof and `d_upper` from an operator you have verified.

"""

LIBRARY_SECTION = """\
## Library of earlier cases
`library/` in your working directory holds what earlier agent runs learned on OTHER codes: per case a note
(`library/entries/<id>/NOTE.md`) and the programs that run kept (`library/entries/<id>/tools/`). Its index:

<library-index>
{index}
</library-index>

"""

PHASE0 = """
### Phase 0 - Consult the library (2-3 minutes, together with Phase 1)
Once you know this code's basic structure, decide whether it belongs to a family already in the library.
- Same family: read that case's NOTE.md and start from its programs. Copy them into your working directory, adapt
  loaders and constants to this instance, and CHECK them (Phase 4) before trusting any verdict. Improve them if you can.
- Related structure: reuse the ideas (reformulation, pruning rules, data layout) in a program of your own.
- Nothing related: proceed from scratch.
Library programs were written by other agents for other instances: verify them, do not assume. A library case never
tells you this code's distance.
"""

MEMORY_DELIVERABLE = """\
4. `memory/` - what the next agent should inherit from this run. It is filed in the library after you finish, so
   write it for a reader who has never seen this code. Create `memory/NOTE.md` as soon as your search works and bring
   it up to date at the end (at most 60 lines), with these headings:
   `## Recognise it by` (n, check weights, classes of disjoint checks, symmetry, coordinates and qubit ordering: enough
   to tell from `kit info` / `kit structure` output whether a new code is of this family);
   `## What worked` (the reformulation, each pruning rule with its one-line justification, data structures);
   `## Measured` (cutoff -> seconds and nodes, on how many cores; growth per step);
   `## What did not work`; `## How to run the tools` (exact commands); `## Limits` (hard-coded sizes, assumptions).
   Copy the programs worth keeping (sources and scripts; no binaries, no large data files) into `memory/tools/`, as
   general across instances of the family as you can make them without spending much time. If you started from a
   library case, name it and record what you changed and what got faster.
"""


EARLIER_SECTION = """\
## Your earlier run on this code
This run continues an earlier run of yours on this exact code, which used its whole time budget. It ended at
{lower} <= d <= {upper}. `earlier_run.json` holds that state:
- lower bound d >= {lower}: your own completed exhaustive search. It counts as established; do not repeat it.
- upper bound d <= {upper}: a {sector}-type logical operator ("witness_support"). Check it once with `kit verify`.
- `earlier_run/` is a copy of that run's working directory: its programs, logs, partial results and notes.
  Compiled programs there may need rebuilding. The library case recorded from that run is also in `library/`
  (the case with this code's size); read its note first.
The goal now is to close the gap between {lower} and {upper}: raise the lower bound from {lower} with a completed
search or proof, and look for an operator lighter than {upper}. Start from the earlier programs and what the earlier
note says worked and did not work, instead of rebuilding them. Your new `answer.json` may state d_lower = {lower}
on the strength of the earlier search; anything above {lower} must be completed in this run.

"""


def build(info, threads, max_command_s, time_limit):
    """The full instructions.  `info["library_index"]` (set when the run has a library) switches on Phase 0."""
    index = info.get("library_index")
    with_library = index is not None
    if with_library and len(index) > 9000:
        index = index[:9000] + "\n... (truncated: read library/INDEX.md for the rest)\n"
    published = info.get("published")
    published_section = ""
    if published:
        weights = published.get("operator_weights") or {}
        section = PUBLISHED_SECTION if published.get("d_lower") is not None else PUBLISHED_SECTION_NO_LOWER
        published_section = section.format(
            lower=published.get("d_lower"), upper=published.get("d_upper"),
            lower_basis=published.get("lower_basis"), upper_basis=published.get("upper_basis"),
            operators=", ".join(f"{sector}-type of weight {weight}" for sector, weight in sorted(weights.items())) or "none",
            note=f"- note: {published['note']}\n" if published.get("note") else "")
    earlier = info.get("earlier")
    earlier_section = EARLIER_SECTION.format(lower=earlier.get("d_lower"), upper=earlier.get("d_upper"),
                                             sector=earlier.get("witness_sector")) if earlier else ""
    return PLAYBOOK.format(n=info["n"], mx=info["hx_rows"], mz=info["hz_rows"], threads=threads,
                           published_section=published_section, earlier_section=earlier_section,
                           max_command_s=int(max_command_s), budget_min=round(time_limit / 60, 1),
                           library_section=LIBRARY_SECTION.format(index=index.strip()) if with_library else "",
                           phase0=PHASE0 if with_library else "",
                           memory_deliverable=MEMORY_DELIVERABLE if with_library else "")
