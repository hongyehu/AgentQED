"""Exact distance decision for a square hypergraph product with circulant factors."""
from functools import cache
import json
import math
import sys
import time

from generic import search as generic_search


def indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def echelon(words):
    pivots = {}
    for v in words:
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return pivots


def in_span(v, pivots):
    while v:
        p = v.bit_length() - 1
        if p not in pivots:
            return False
        v ^= pivots[p]
    return True


def kernel(rows, m):
    pivots = sorted(echelon(rows).items())
    free = set(range(m)) - {p for p, _ in pivots}
    basis = []
    for j in sorted(free):
        v = 1 << j
        for p, row in pivots:
            if (row & v).bit_count() % 2:
                v |= 1 << p
        basis.append(v)
    return basis


def lightest(basis):
    best = v = 0
    total = (1 << len(basis)) - 1
    for step in range(1, total + 1):
        # Consecutive Gray-code messages differ at the least significant set bit of step.
        v ^= basis[(step & -step).bit_length() - 1]
        if not best or v.bit_count() < best.bit_count():
            best = v
    return best, total


def orthogonal_lower(basis, m):
    signatures = [sum(((v >> j) & 1) << k for k, v in enumerate(basis))
                  for j in range(m)]
    # A weight-one orthogonal word needs a zero column; a weight-two one needs two equal columns.
    if 0 in signatures:
        return 1
    return 2 if len(set(signatures)) != m else 3


def product_search(code, sector, cutoff):
    start = time.perf_counter()
    n = code["n"]
    m = math.isqrt(n // 2)
    block = m * m
    checks, stabs = (code["hx"], code["hz"]) if sector == "Z" else (code["hz"], code["hx"])

    def fallback():
        print("using general Tanner search", file=sys.stderr)
        return generic_search(code, sector, cutoff)

    if n != 2 * block or not checks:
        return fallback()

    def transpose(q):
        b, k = divmod(q, block)
        i, j = divmod(k, m)
        return b * block + j * m + i

    # Use the same product convention for both sectors. Check the resulting identities against the actual rows.
    def orient(row):
        return tuple(sorted(row if sector == "Z" else map(transpose, row)))

    first = orient(checks[0])
    left = [divmod(q, m) for q in first if q < block]
    right = [divmod(q - block, m) for q in first if q >= block]
    if not left or not right:
        return fallback()
    i, j = right[0][0], left[0][1]
    f = [(x - i) % m for x, _ in left]
    g = [(j - y) % m for _, y in right]

    def rows(boundaries):
        for i in range(m):
            for j in range(m):
                if boundaries:
                    u = [i*m + (j+a)%m for a in g]
                    v = [block + (i-a)%m*m + j for a in f]
                else:
                    u = [(i+a)%m*m + j for a in f]
                    v = [block + i*m + (j-a)%m for a in g]
                yield tuple(sorted(u + v))

    if set(map(orient, checks)) != set(rows(False)):
        return fallback()
    full = set(rows(True))
    supplied = set(map(orient, stabs))
    if not supplied.issubset(full):
        return fallback()

    # Odd degree in both blocks forces every zero-syndrome support to have even weight.
    if len(f) % 2 and len(g) % 2:
        cutoff -= cutoff % 2

    def circulant(offsets):
        return [sum(1 << ((i+a) % m) for a in offsets) for i in range(m)]

    # Reversal of coordinates conjugates a circulant to its transpose.
    def reverse(v):
        return sum(1 << (-j % m) for j in indices(v))

    @cache
    def factor(offsets):
        basis = kernel(circulant(offsets), m)
        word, nodes = lightest(basis)
        return basis, word, nodes

    f_key, g_key = tuple(sorted(f)), tuple(sorted(g))
    ker_a, a, nodes_a = factor(f_key)
    ker_b, b, nodes_b = factor(g_key)
    ker_at = [reverse(v) for v in ker_a]
    bt = reverse(b)
    nodes = nodes_a + (nodes_b if f_key != g_key else 0)
    candidates = []
    # A nonzero Uc projection is in ker A. A single column realizes its minimum if some c_j=1.
    if a and ker_b:
        j = next(indices(ker_b[0]))
        candidates.append([i*m + j for i in indices(a)])
    # A nonzero h^T V projection lies in the left kernel of B. One row realizes its minimum if h_i=1.
    if bt and ker_at:
        i = next(indices(ker_at[0]))
        candidates.append([block + i*m + j for j in indices(bt)])

    # If deleting boundaries changes their span, at least one omitted generator is outside the supplied span.
    new_boundary = None
    if full != supplied:
        def mask(row):
            return sum(1 << q for q in row)
        pivots = echelon(map(mask, supplied))
        new_boundary = next((row for row in sorted(full - supplied)
                             if not in_span(mask(row), pivots)), None)
        if new_boundary is not None:
            candidates.append(list(new_boundary))

    ans = min(candidates, key=len, default=None)
    if ans is None or len(ans) > cutoff:
        ans = None
        if new_boundary is not None:
            # Pure supports have weight at least a factor distance. Mixed boundaries need a nonzero row
            # of U in row(B) and a nonzero column of V in col(A), in two disjoint qubit blocks.
            lower = min(a.bit_count() if a else math.inf, bt.bit_count() if bt else math.inf,
                        orthogonal_lower(ker_b, m) + orthogonal_lower(ker_at, m))
            if cutoff >= lower:
                return fallback()
    print(f"product factor_words={nodes} seconds={time.perf_counter()-start:.6f} cores=1",
          file=sys.stderr)
    return sorted(map(transpose, ans) if sector == "X" else ans) if ans is not None else None


if __name__ == "__main__":
    path, sector, cutoff = sys.argv[1:]
    if sector not in ("X", "Z"):
        sys.exit("sector must be X or Z")
    with open(path) as stream:
        code = json.load(stream)
    support = product_search(code, sector, int(cutoff))
    print(json.dumps({"status": "EXCLUDED"} if support is None else
                     {"status": "WITNESS", "weight": len(support), "support": support}))
