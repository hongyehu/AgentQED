#!/usr/bin/env python3
"""Soundness test for the AI toolbox's exhaustive engine (run on the compute side):

    .venv-ai/bin/python tests/test_exact.py --cases 1
    .venv-ai/bin/python tests/test_exact.py --cases 100

The first case is the bundled Steane code. For this and subsequent random CSS
codes, compute both sector distances by brute force and compare with `qd exact`:
  * the cutoff d-1 must come back EXCLUDED when d > 1,
  * the cutoff d must return a witness of weight d,
  * --optimize must return exactly the distance,
with and without symmetry reduction and with one or several threads.
"""
import argparse
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "aitools"))

from qdtools import gf2  # noqa: E402

ENV = dict(os.environ, PATH=f"{ROOT}/.venv-ai/bin:{ROOT}/aitools/bin:" + os.environ["PATH"])


def qd(*args):
    proc = subprocess.run(["qd", *map(str, args)], capture_output=True, text=True, env=ENV)
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr[-600:])
    return json.loads(proc.stdout)


def brute_sector_distance(n, checks, stabs):
    """Minimum weight of a kernel vector of `checks` outside rowspace(stabs); None if k = 0."""
    kernel = gf2.kernel([gf2.from_support(r) for r in checks], n)
    echelon = gf2.Echelon([gf2.from_support(r) for r in stabs])
    if len(kernel) > 20:
        return "skip"
    best = None
    for mask in range(1, 1 << len(kernel)):
        word, bit = 0, 0
        while mask:
            if mask & 1:
                word ^= kernel[bit]
            mask >>= 1
            bit += 1
        if word not in echelon:
            weight = word.bit_count()
            if best is None or weight < best:
                best = weight
    return best


def random_classical(rng, rows, cols, weight):
    return [sorted(rng.sample(range(cols), min(weight, cols))) for _ in range(rows)]


def hypergraph_product(h1, n1, h2, n2):
    """HGP of two classical parity-check matrices given as sparse rows."""
    m1, m2 = len(h1), len(h2)
    def q1(i, j):
        return i * n2 + j
    def q2(a, b):
        return n1 * n2 + a * m2 + b
    hx = [sorted([q1(i, j) for i in h1[a]] + [q2(a, b) for b in range(m2) if j in h2[b]])
          for a in range(m1) for j in range(n2)]
    hz = [sorted([q1(i, j) for j in h2[b]] + [q2(a, b) for a in range(m1) if i in h1[a]])
          for i in range(n1) for b in range(m2)]
    return n1 * n2 + m1 * m2, hx, hz


def random_lifted_product(rng, m, r=1, *, dihedral=False, width=1):
    """Lift two single-row matrices over Z_m × Z_r, or the dihedral group for r=2."""
    size = m * r

    def mul(g, h):
        # Encode (x, y) as x*r + y. A reflection reverses the next rotation.
        x, y = divmod(g, r)
        u, v = divmod(h, r)
        if dihedral and y:
            u = -u
        return ((x + u) % m) * r + (y + v) % r

    weight = 1 if width == 2 else rng.randint(2, 3)
    left = random_classical(rng, width, size, weight)
    right = random_classical(rng, width, size, weight)
    hx = [[] for _ in range(width * size)]
    hz = [[] for _ in range(width * size)]
    offset = width * width * size
    # Left and right actions commute. Each X/Z overlap from the first block
    # is paired with one in the last block at (a*g)*b = a*(g*b).
    for i, j, g in itertools.product(range(width), range(width), range(size)):
        q = (i * width + j) * size + g
        for a in left[i]:
            hx[j * size + mul(a, g)].append(q)
        for b in right[j]:
            hz[i * size + mul(g, b)].append(q)
    for i, g in itertools.product(range(width), range(size)):
        hx[i * size + g].extend(offset + mul(g, b) for b in right[i])
        hz[i * size + g].extend(offset + mul(a, g) for a in left[i])
    return offset + size, hx, hz


def random_case(rng):
    kind = rng.choice(["hgp", "gb", "bb", "dihedral", "mono"])
    if kind == "hgp":
        n1, n2 = rng.randint(3, 5), rng.randint(3, 5)
        h1 = random_classical(rng, rng.randint(2, n1 - 1), n1, rng.randint(2, 3))
        h2 = random_classical(rng, rng.randint(2, n2 - 1), n2, rng.randint(2, 3))
        n, hx, hz = hypergraph_product(h1, n1, h2, n2)
    elif kind == "gb":
        n, hx, hz = random_lifted_product(rng, rng.randint(5, 14))
    elif kind == "bb":
        n, hx, hz = random_lifted_product(rng, rng.randint(2, 4), rng.randint(2, 4))
    elif kind == "dihedral":
        n, hx, hz = random_lifted_product(rng, rng.randint(3, 6), 2, dihedral=True)
    else:
        n, hx, hz = random_lifted_product(rng, rng.randint(3, 5), width=2)
    return kind, {"n": n, "hx": hx, "hz": hz}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cases", type=int, default=200, help="number of codes, including Steane as the first case")
    parser.add_argument("--seed", type=int, default=7)
    args = parser.parse_args()
    if args.cases < 1:
        parser.error("--cases must be positive")
    rng = random.Random(args.seed)
    tested = skipped = 0
    with tempfile.TemporaryDirectory() as tmp:
        ENV["TMPDIR"] = tmp
        code_path, sym_path = Path(tmp) / "code.json", Path(tmp) / "sym.json"
        while tested < args.cases:
            if tested == 0:
                kind = "steane"
                doc = json.loads((ROOT / "examples/steane/steane.json").read_text())
            else:
                kind, doc = random_case(rng)
            n, hx, hz = doc["n"], doc["hx"], doc["hz"]
            truth = {"Z": brute_sector_distance(n, hx, hz), "X": brute_sector_distance(n, hz, hx)}
            if kind == "steane":
                assert truth == {"Z": 3, "X": 3}, f"unexpected Steane distances: {truth}"
            if "skip" in truth.values() or truth["Z"] is None:
                skipped += 1
                continue
            code_path.write_text(json.dumps(doc))
            qd("sym", code_path, "-o", sym_path)
            info = qd("info", code_path)
            assert info["css_commutes"], f"{kind}: X and Z checks do not commute"
            for sector, sym, threads, redundant in itertools.product("ZX", (None, sym_path), (1, 4), (False, True)):
                d = truth[sector]
                extra = (["--sym", sym] if sym else []) + (["--redundant"] if redundant else [])
                label = (f"case {tested + 1} [{kind}] n={n} k={info['k']} sector {sector} d={d} sym={bool(sym)} "
                         f"t={threads} redundant={redundant}")
                best = qd("exact", code_path, "--sector", sector, "--cutoff", n, "--threads", threads,
                          "--optimize", *extra)
                assert best["status"] == "OPTIMAL" and best["weight"] == d, f"{label}: optimize gave {best}"
                check = qd("verify", code_path, "--sector", sector, "--support", ",".join(map(str, best["witness"])))
                assert check["nontrivial_logical"] and check["weight"] == d, f"{label}: bad witness {check}"
                if d > 1:
                    below = qd("exact", code_path, "--sector", sector, "--cutoff", d - 1, "--threads", threads, *extra)
                    assert below["status"] == "EXCLUDED", f"{label}: cutoff d-1 gave {below}"
                at = qd("exact", code_path, "--sector", sector, "--cutoff", d, "--threads", threads, *extra)
                assert at["status"] == "WITNESS" and at["weight"] == d, f"{label}: cutoff d gave {at}"
                if info["even_weight_only"][sector]:
                    assert d % 2 == 0, f"{label}: even-only flag contradicts odd distance"
            tested += 1
            if tested == 1 or tested % 25 == 0:
                print(f"Case {tested} OK: {kind} n={n} k={info['k']} dX={truth['X']} dZ={truth['Z']}", flush=True)
    print(f"PASS: {tested} code{'s' if tested != 1 else ''}, {skipped} skipped (kernel too large or k=0)")


if __name__ == "__main__":
    main()
