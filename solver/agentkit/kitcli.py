"""kit — analysis utilities for an agent that must work out a CSS code's distance itself.

Utilities only: exact linear algebra, structure reports, symmetry detection,
witness checks, quotients, file export and planted-control instances.  There is
deliberately no distance solver here.  Every command prints one JSON object.
"""
import argparse
import collections
import json
import sys
import time
from pathlib import Path

from qdtools import core, gf2
from qdtools.css import CSS

SECTORS = ("X", "Z")


# ---------------------------------------------------------------------------
# structure report
# ---------------------------------------------------------------------------
def check_classes(rows, n):
    """Greedy partition of checks into classes of pairwise disjoint checks."""
    touching = collections.defaultdict(list)
    for index, row in enumerate(rows):
        for q in row:
            touching[q].append(index)
    colour = {}
    for index, row in enumerate(rows):
        used = {colour[j] for q in row for j in touching[q] if j in colour}
        c = 0
        while c in used:
            c += 1
        colour[index] = c
    classes = collections.defaultdict(list)
    for index, c in colour.items():
        classes[c].append(index)
    report = []
    for c in sorted(classes):
        covered = sum(len(rows[i]) for i in classes[c])
        report.append({"class": c, "checks": len(classes[c]), "qubits_covered": covered,
                       "covers_every_qubit_once": covered == n})
    return report, colour


def girth_sample(rows, n, samples=24, max_depth=7):
    """Shortest Tanner-graph cycle through a few sample checks (None if longer than 2*max_depth)."""
    qubit_rows = collections.defaultdict(list)
    for index, row in enumerate(rows):
        for q in row:
            qubit_rows[q].append(index)
    best = None
    step = max(1, len(rows) // samples)
    for root in list(range(0, len(rows), step))[:samples]:
        dist = {("c", root): 0}
        parent = {("c", root): None}
        frontier = [("c", root)]
        depth = 0
        while frontier and depth < max_depth and (best is None or 2 * depth < best):
            nxt = []
            for node in frontier:
                kind, index = node
                neighbours = [("q", q) for q in rows[index]] if kind == "c" else [("c", r) for r in qubit_rows[index]]
                for other in neighbours:
                    if other == parent[node]:
                        continue
                    if other in dist:
                        cycle = dist[node] + dist[other] + 1
                        if best is None or cycle < best:
                            best = cycle
                    else:
                        dist[other] = dist[node] + 1
                        parent[other] = node
                        nxt.append(other)
            frontier = nxt
            depth += 1
    return best


def overlap_histogram(rows_a, rows_b, same):
    """Histogram of |row ∩ row'| over intersecting pairs (pairs sharing at least one qubit)."""
    touching = collections.defaultdict(list)
    for index, row in enumerate(rows_b):
        for q in row:
            touching[q].append(index)
    counts = collections.Counter()
    budget = 4_000_000
    for i, row in enumerate(rows_a):
        local = collections.Counter()
        for q in row:
            for j in touching[q]:
                if not same or j > i:
                    local[j] += 1
        for value in local.values():
            counts[value] += 1
        budget -= len(local)
        if budget < 0:
            return {"sampled_rows": i + 1, **{str(k): v for k, v in sorted(counts.items())}}
    return {str(k): v for k, v in sorted(counts.items())}


def structure(code):
    out = {"n": code.n}
    for name, rows in (("hx", code.hx), ("hz", code.hz)):
        column = collections.Counter(q for row in rows for q in row)
        classes, _ = check_classes(rows, code.n)
        out[name] = {
            "rows": len(rows),
            "row_weight_histogram": {str(k): v for k, v in sorted(collections.Counter(map(len, rows)).items())},
            "column_weight_histogram": {str(k): v for k, v in sorted(
                collections.Counter(column.get(q, 0) for q in range(code.n)).items())},
            "disjoint_check_classes": classes,
            "pairwise_overlap_histogram": overlap_histogram(rows, rows, True),
            "tanner_girth_sampled": girth_sample(rows, code.n),
        }
    out["x_z_overlap_histogram"] = overlap_histogram(code.hx, code.hz, False)
    out["notes"] = [
        "disjoint_check_classes: a greedy partition of each side's checks into classes of pairwise disjoint checks; "
        "a class that covers every qubit once is a perfect matching of qubits to checks",
        "pairwise_overlap_histogram: sizes of row intersections among intersecting pairs on the same side",
        "tanner_girth_sampled: shortest cycle of that side's Tanner graph through a sample of checks",
    ]
    return out


# ---------------------------------------------------------------------------
# planted controls
# ---------------------------------------------------------------------------
def planted_control(code, sector, perms):
    """The same checks with a few stabilizer rows deleted, so that a logical operator of
    known weight exists in `sector`.

    One stabilizer row r and all its images under the given symmetries are removed
    from the stabilizer side.  If r is not generated by the remaining rows, r itself is
    now a nontrivial logical operator of weight |r|, and the control keeps the symmetry.
    """
    side = "z" if sector == "Z" else "x"
    rows = [tuple(row) for row in (code.hz if side == "z" else code.hx)]
    index = {row: i for i, row in enumerate(rows)}
    maps = [m for m in (core.row_map(rows, perm) for perm in perms) if m is not None]
    seen = set()
    for start in sorted(range(len(rows)), key=lambda i: len(rows[i])):
        if start in seen:
            continue
        orbit, frontier = {start}, [start]
        while frontier:
            i = frontier.pop()
            for mapping in maps:
                j = mapping[i]
                if j not in orbit:
                    orbit.add(j)
                    frontier.append(j)
        seen |= orbit
        kept = [list(row) for i, row in enumerate(rows) if i not in orbit]
        echelon = gf2.Echelon(gf2.from_support(row) for row in kept)
        if gf2.from_support(rows[start]) in echelon:
            continue  # this row is redundant: deleting its orbit plants nothing
        doc = {"n": code.n, "hx": code.hx if side == "z" else kept, "hz": kept if side == "z" else code.hz,
               "control": {"sector": sector, "planted_weight": len(rows[start]),
                           "planted_support": list(rows[start]), "rows_removed": len(orbit),
                           "symmetries_respected": len(maps), "symmetries_ignored": len(perms) - len(maps)}}
        return doc
    raise SystemExit("no stabilizer row can be planted: every row is generated by the others' orbits")


# ---------------------------------------------------------------------------
def main(argv=None):
    parser = argparse.ArgumentParser(prog="kit", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("info", help="n, k, ranks, check weights, components, even-weight flags")
    p.add_argument("code")
    p = sub.add_parser("structure", help="degree histograms, disjoint check classes, overlaps, girth")
    p.add_argument("code")
    p = sub.add_parser("sym", help="qubit permutations preserving both check spaces; X<->Z exchange")
    p.add_argument("code")
    p.add_argument("-o", "--output", help="write {generators, exchange} JSON here")
    p = sub.add_parser("verify", help="is this support a nontrivial logical operator?")
    p.add_argument("code")
    p.add_argument("--sector", choices=SECTORS, required=True)
    p.add_argument("--support", required=True, help="comma-separated qubits, or @file.json")
    p = sub.add_parser("quotient", help="fold the code by a symmetry subgroup")
    p.add_argument("code")
    p.add_argument("--sym", required=True)
    p.add_argument("--element", action="append", required=True, help="GEN^POWER, e.g. 0^16 (repeatable)")
    p.add_argument("-o", "--output", required=True)
    p = sub.add_parser("pullback", help="lift a quotient support back to the original code")
    p.add_argument("quotient")
    p.add_argument("--support", required=True)
    p = sub.add_parser("export", help="plain-text sector file for your own programs")
    p.add_argument("code")
    p.add_argument("--sector", choices=SECTORS, required=True)
    p.add_argument("-o", "--output", required=True)
    p = sub.add_parser("control", help="same checks with a planted logical operator of known weight")
    p.add_argument("code")
    p.add_argument("--sector", choices=SECTORS, required=True)
    p.add_argument("--sym", help="JSON from `kit sym -o`; the control keeps these symmetries")
    p.add_argument("-o", "--output", required=True)
    args = parser.parse_args(argv)

    if args.command == "pullback":
        doc = json.loads(Path(args.quotient).read_text())
        lifted = sorted(q for o in core.parse_support(args.support) for q in doc["orbits"][o])
        core.emit({"weight": len(lifted), "support": lifted})
        return
    code = CSS.load(args.code)
    if args.command == "info":
        core.emit(core.info(code))
    elif args.command == "structure":
        core.emit(structure(code))
    elif args.command == "sym":
        t0 = time.monotonic()
        perms, exchange = core.find_symmetries(code)
        if args.output:
            Path(args.output).write_text(json.dumps({"generators": perms, "exchange": exchange}))
        core.emit({"generators": len(perms), "generator_orders": [core.order_of(g) for g in perms],
                   "qubit_orbits": len(core.orbits_of(code.n, perms)), "sector_exchange": exchange is not None,
                   "written_to": args.output, "seconds": round(time.monotonic() - t0, 3),
                   "note": "generators preserve both check row spaces; a sector exchange implies d_X = d_Z"})
    elif args.command == "verify":
        support = sorted(set(core.parse_support(args.support)))
        core.emit({"sector": args.sector, **core.verify_supports(code, args.sector, [support])[0]})
    elif args.command == "quotient":
        symmetry = core.load_symmetry(code, args.sym)
        elements = []
        for text in args.element:
            gen, _, power = text.partition("^")
            elements.append(core.compose_power(symmetry["generators"][int(gen)], int(power or 1)))
        doc = core.quotient_code(code, elements)
        Path(args.output).write_text(json.dumps(doc))
        core.emit({"n": doc["n"], "hx_rows": len(doc["hx"]), "hz_rows": len(doc["hz"]),
                   "orbit_sizes": sorted({len(o) for o in doc["orbits"]}), "written_to": args.output})
    elif args.command == "export":
        checks, stabs = code.checks(args.sector), code.stabilizers(args.sector)
        lines = [f"{code.n} {len(checks)} {len(stabs)}"]
        lines += [" ".join(map(str, [len(row), *row])) for row in checks + stabs]
        Path(args.output).write_text("\n".join(lines) + "\n")
        core.emit({"written_to": args.output, "format": "n mc ms / mc check rows / ms stabilizer rows; "
                   "each row: count then qubit indices", "checks": len(checks), "stabilizers": len(stabs)})
    elif args.command == "control":
        perms = core.load_symmetry(code, args.sym)["generators"] if args.sym else []
        doc = planted_control(code, args.sector, perms)
        Path(args.output).write_text(json.dumps(doc))
        core.emit({"written_to": args.output, **doc["control"],
                   "meaning": f"in this file a nontrivial {args.sector}-type logical operator of weight "
                              f"{doc['control']['planted_weight']} exists; a complete search with that cutoff "
                              "must report a witness"})


if __name__ == "__main__":
    sys.exit(main())
