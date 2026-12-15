"""qd — distance toolbox for CSS codes (see README.md next to this package).

Every subcommand prints one JSON object on stdout; progress goes to stderr.
The analysis utilities live in core.py; this file adds the solvers and the CLI.
"""
import argparse
import json
import sys
import time
from pathlib import Path

from .core import (BIN, SECTORS, compose_power, default_threads, emit, find_symmetries, info, linear_facts,
                   load_symmetry, native_input, orbits_of, order_of, parse_support, quotient_code, run_native,
                   verify_supports)
from .css import CSS


# ---------------------------------------------------------------------------
# solvers
# ---------------------------------------------------------------------------
def redundant_rows(rows):
    """Implied parity checks that sharpen propagation and the packing bound.

    Checks are greedily coloured so that same-coloured checks are disjoint.  For
    every check c and every other colour f the row  c + (sum of the f-coloured
    checks through the qubits of c)  is added: it lives on the second
    neighbourhood of c.  All added rows are sums of given rows, so the code and
    every exclusion result are unchanged — only the search effort changes.
    """
    touching = {}
    for index, row in enumerate(rows):
        for q in row:
            touching.setdefault(q, []).append(index)
    colour = {}
    for index, row in enumerate(rows):
        used = {colour[j] for q in row for j in touching[q] if j in colour}
        c = 0
        while c in used:
            c += 1
        colour[index] = c
    palette = sorted(set(colour.values()))
    seen = {tuple(row) for row in rows}
    extra = []
    for index, row in enumerate(rows):
        for f in palette:
            if f == colour[index]:
                continue
            acc = set(row)
            for q in row:
                for j in touching[q]:
                    if colour[j] == f:
                        acc ^= set(rows[j])
            image = tuple(sorted(acc))
            if image and image not in seen:
                seen.add(image)
                extra.append(list(image))
    return extra


def upper_bound(code, sector, seconds, threads, target=0, seed=1):
    out = run_native([BIN / "qd_isd", native_input(code, sector), "--threads", threads, "--time", seconds,
                      "--target", target, "--seed", seed], timeout=seconds + 3600)
    out.update(sector=sector, code_id=code.fingerprint())
    return out


def exclude(code, sector, cutoff, perms, seconds, threads, optimize=False, redundant=False):
    """Exhaustive search through weight `cutoff` (sound only with verified perms)."""
    even = linear_facts(code)["even_only"][sector]
    effective = cutoff - 1 if (even and cutoff % 2) else cutoff
    if effective < 1:
        return {"status": "EXCLUDED", "sector": sector, "cutoff": cutoff, "effective_cutoff": effective,
                "nodes": 0, "seconds": 0.0, "lower_bound": cutoff + 1, "code_id": code.fingerprint()}
    extra = None
    if redundant:
        key = ("redundant", sector)
        if key not in code._cache:
            code._cache[key] = redundant_rows(code.checks(sector))
        extra = code._cache[key]
    argv = [BIN / "qd_exact", native_input(code, sector, perms, extra), effective, "--threads", threads]
    if seconds:
        argv += ["--time", seconds]
    if optimize:
        argv.append("--optimize")
    out = run_native(argv, timeout=(seconds + 3600) if seconds else None)
    out.update(sector=sector, cutoff=cutoff, effective_cutoff=effective, code_id=code.fingerprint(),
               redundant_checks=bool(redundant))
    if out["status"] == "EXCLUDED":
        out["lower_bound"] = cutoff + 1
        out["meaning"] = f"no nontrivial {sector}-type logical operator of weight <= {cutoff} exists"
    elif out["status"] == "OPTIMAL":
        out["exact_sector_distance"] = out["weight"]
    return out


# ---------------------------------------------------------------------------
# one-shot pipeline
# ---------------------------------------------------------------------------
def distance(code, ub_seconds, exact_seconds, threads, use_symmetry=True, log=None, redundant=False):
    """Upper bounds by randomized search, then exhaustive deepening to meet them."""
    say = log or (lambda *a: None)
    t0 = time.monotonic()
    facts = linear_facts(code)
    if facts["k"] <= 0:
        return {"error": "k = 0: the code has no logical operators"}
    perms, exchange = [], None
    if use_symmetry:
        try:
            perms, exchange = find_symmetries(code)
        except Exception as error:  # symmetry is an optimisation only
            say(f"symmetry search failed: {error}")
    say(f"symmetry: {len(perms)} generators, {len(orbits_of(code.n, perms))} qubit orbits, "
        f"sector exchange {'found' if exchange else 'not found'}")
    sectors = ["Z"] if exchange else ["Z", "X"]
    state = {}
    for sector in sectors:
        ub = upper_bound(code, sector, ub_seconds, threads)
        even = facts["even_only"][sector]
        state[sector] = {"upper": ub.get("weight"), "witness": ub.get("witness"), "lower": 2 if even else 1,
                         "ub_hits": ub.get("hits"), "ub_distinct": ub.get("distinct_minimum_words"),
                         "even_only": even}
        say(f"sector {sector}: randomized upper bound {ub.get('weight')} ({ub.get('hits')} hits)")
    deadline = time.monotonic() + exact_seconds
    complete = True
    proofs = []  # completed exhaustive exclusions, the evidence behind the lower bounds
    for sector in sorted(sectors, key=lambda s: state[s]["upper"]):
        info_s = state[sector]
        step = 2 if info_s["even_only"] else 1
        # Invariant: no logical of this sector has weight < info_s["lower"].
        # Only weights below the best witness of either sector matter for d.
        while info_s["lower"] < min(state[s]["upper"] for s in sectors):
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                complete = False
                break
            cutoff = info_s["lower"]
            out = exclude(code, sector, cutoff, perms, remaining, threads, redundant=redundant)
            say(f"sector {sector} cutoff {cutoff}: {out['status']} nodes={out.get('nodes')} t={out.get('seconds')}")
            if out["status"] == "EXCLUDED":
                proofs.append({"status": "EXCLUDED", "sector": sector, "cutoff": cutoff, "nodes": out.get("nodes"),
                               "seconds": out.get("seconds"), "code_id": code.fingerprint()})
                info_s["lower"] = cutoff + step
            elif "witness" in out:  # weight == cutoff, because everything lighter is excluded
                info_s["upper"], info_s["witness"] = out["weight"], out["witness"]
                break
            else:
                complete = False
                break
        info_s["lower"] = min(info_s["lower"], info_s["upper"])
    if exchange:
        state["X"] = dict(state["Z"], witness=sorted(exchange[q] for q in state["Z"]["witness"]),
                          via="sector exchange symmetry")
    upper = min(state[s]["upper"] for s in SECTORS)
    lower = min(state[s]["lower"] for s in SECTORS)
    return {"d": upper if lower == upper else None, "d_lower": lower, "d_upper": upper,
            "certified": lower == upper, "search_complete": complete, "n": code.n, "k": facts["k"],
            "sectors": {s: {key: state[s].get(key) for key in ("lower", "upper", "witness", "ub_hits",
                                                               "ub_distinct", "even_only", "via")}
                        for s in SECTORS},
            "symmetry_generators": len(perms), "sector_exchange": bool(exchange),
            "exclusions": proofs, "code_id": code.fingerprint(),
            "seconds": round(time.monotonic() - t0, 3)}


# ---------------------------------------------------------------------------
def main(argv=None):
    parser = argparse.ArgumentParser(prog="qd", description="CSS code distance toolbox")
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("info", help="parameters and basic structure")
    p.add_argument("code")

    p = sub.add_parser("sym", help="find qubit-permutation symmetries (Tanner graph automorphisms)")
    p.add_argument("code")
    p.add_argument("-o", "--output", help="write {generators, exchange} JSON here")

    p = sub.add_parser("ub", help="randomized search for a low-weight logical (upper bound)")
    p.add_argument("code")
    p.add_argument("--sector", choices=["X", "Z", "both"], default="both")
    p.add_argument("--time", type=float, default=10.0)
    p.add_argument("--threads", type=int, default=default_threads())
    p.add_argument("--target", type=int, default=0, help="stop as soon as a logical of at most this weight is found")
    p.add_argument("--seed", type=int, default=1)

    p = sub.add_parser("exact", help="exhaustive search through a weight cutoff (lower bound / exact)")
    p.add_argument("code")
    p.add_argument("--sector", choices=SECTORS, required=True)
    p.add_argument("--cutoff", type=int, required=True, help="inclusive: EXCLUDED proves d_sector >= cutoff+1")
    p.add_argument("--sym", help="JSON from `qd sym -o` (verified again before use)")
    p.add_argument("--time", type=float, default=0, help="seconds; 0 = no limit")
    p.add_argument("--threads", type=int, default=default_threads())
    p.add_argument("--optimize", action="store_true",
                   help="keep searching below every witness found: on completion the reported weight is the "
                        "exact sector distance if it is <= cutoff")
    p.add_argument("--redundant", action="store_true",
                   help="add implied second-neighbourhood parity checks; same code and same guarantees, often far "
                        "fewer nodes (compare `nodes`/`seconds` at a small cutoff with and without)")

    p = sub.add_parser("verify", help="check that a support is a nontrivial logical operator")
    p.add_argument("code")
    p.add_argument("--sector", choices=SECTORS, required=True)
    p.add_argument("--support", required=True, help="comma-separated qubit indices, or @file.json")

    p = sub.add_parser("quotient", help="fold the code by a symmetry subgroup (smaller code of invariant operators)")
    p.add_argument("code")
    p.add_argument("--sym", required=True, help="JSON from `qd sym -o`")
    p.add_argument("--element", action="append", required=True,
                   help="subgroup generator as GEN^POWER, e.g. 0^16 = generator 0 applied 16 times (repeatable)")
    p.add_argument("-o", "--output", required=True, help="quotient code JSON (also stores the orbits)")

    p = sub.add_parser("pullback", help="lift a support of a quotient code back to the original code")
    p.add_argument("quotient", help="JSON written by `qd quotient`")
    p.add_argument("--support", required=True)

    p = sub.add_parser("distance", help="one-shot pipeline: symmetry + randomized upper bound + exhaustive deepening")
    p.add_argument("code")
    p.add_argument("--ub-time", type=float, default=10.0, help="seconds of randomized search per sector")
    p.add_argument("--exact-time", type=float, default=300.0, help="total seconds for exhaustive search")
    p.add_argument("--threads", type=int, default=default_threads())
    p.add_argument("--no-symmetry", action="store_true")
    p.add_argument("--redundant", action="store_true", help="use implied parity checks in the exhaustive search")

    args = parser.parse_args(argv)
    if args.command == "pullback":
        doc = json.loads(Path(args.quotient).read_text())
        lifted = sorted(q for o in parse_support(args.support) for q in doc["orbits"][o])
        emit({"weight": len(lifted), "support": lifted,
              "note": "undetectable in the original code if the input was undetectable in the quotient; "
                      "check nontriviality with `qd verify`"})
        return
    code = CSS.load(args.code)

    if args.command == "info":
        emit(info(code))
    elif args.command == "sym":
        t0 = time.monotonic()
        perms, exchange = find_symmetries(code)
        if args.output:
            Path(args.output).write_text(json.dumps({"generators": perms, "exchange": exchange}))
        emit({"generators": len(perms), "generator_orders": [order_of(g) for g in perms],
              "qubit_orbits": len(orbits_of(code.n, perms)), "sector_exchange": exchange is not None,
              "written_to": args.output, "seconds": round(time.monotonic() - t0, 3),
              "code_id": code.fingerprint(),
              "note": "generators preserve both check row spaces; a sector exchange implies d_X = d_Z"})
    elif args.command == "ub":
        sectors = SECTORS if args.sector == "both" else (args.sector,)
        emit({s: upper_bound(code, s, args.time, args.threads, args.target, args.seed) for s in sectors})
    elif args.command == "exact":
        symmetry = load_symmetry(code, args.sym)
        emit(exclude(code, args.sector, args.cutoff, symmetry["generators"], args.time, args.threads, args.optimize,
                     args.redundant))
    elif args.command == "verify":
        support = sorted(set(parse_support(args.support)))
        result = verify_supports(code, args.sector, [support])[0]
        emit({"sector": args.sector, **result})
    elif args.command == "quotient":
        symmetry = load_symmetry(code, args.sym)
        elements = []
        for text in args.element:
            gen, _, power = text.partition("^")
            elements.append(compose_power(symmetry["generators"][int(gen)], int(power or 1)))
        doc = quotient_code(code, elements)
        Path(args.output).write_text(json.dumps(doc))
        emit({"n": doc["n"], "hx_rows": len(doc["hx"]), "hz_rows": len(doc["hz"]),
              "orbit_sizes": sorted({len(o) for o in doc["orbits"]}), "written_to": args.output,
              "note": "run any qd command on the quotient file; lift supports with `qd pullback`"})
    elif args.command == "distance":
        emit(distance(code, args.ub_time, args.exact_time, args.threads, not args.no_symmetry,
                      log=lambda message: print(message, file=sys.stderr, flush=True), redundant=args.redundant))


if __name__ == "__main__":
    main()
