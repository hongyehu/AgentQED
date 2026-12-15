"""Validate the actual syndrome geometry and build the actual stabilizer basis."""
import itertools
import json
import math
import os
import sys
from pathlib import Path
from geometry import geom, trans

path, sector, limit, out = sys.argv[1:5]
W = int(limit)
if W < 0:
    raise ValueError("negative cutoff")
try:
    m, A, S, full, norm = geom(path, sector)
    assert m == 75
    assert all(len(A[r][i]) == 2 - (r == i) for r in range(3) for i in range(7))
except (AssertionError, IndexError):
    from generic import search
    support = search(json.loads(Path(path).read_text()), sector, W)
    print(json.dumps(dict(status="EXCLUDED") if support is None else
                     dict(status="WITNESS", weight=len(support), support=support)))
    sys.exit()

basis = {}
def reduce_vector(v):
    while v and v.bit_length() in basis:
        v ^= basis[v.bit_length()]
    return v

for row in S:
    v = reduce_vector(sum(1 << q for q in row))
    if v:
        basis[v.bit_length()] = v

if not os.getenv("QD_NO_PROPOSALS"):
    H = [sum(1 << trans(q, m) for q in row) for row in full]
    def offer(row):
        if len(row) > W:
            return
        v = sum(1 << q for q in row)
        if reduce_vector(v) and all((v & h).bit_count() % 2 == 0 for h in H):
            supp = sorted(map(norm, row))
            print(json.dumps(dict(status="WITNESS", weight=len(supp), support=supp)))
            sys.exit()
    for row in sorted(full - S, key=len):
        offer(row)
    # On an all-binomial fibre, zero syndrome means invariance under each offset difference.
    for i in range(3, 7):
        step = math.gcd(m, *(r[i][1] - r[i][0] for r in A))
        if m // step <= W:
            for j, b in itertools.product(range(7), range(step)):
                offer([m*(7*i+j)+t for t in range(b, m, step)])

def shift(row):
    return tuple(sorted(m*(q//m)+(q+1) % m for q in row))
sym = all(shift(row) in S for row in S)
with open(out, "w") as f:
    print(m, len(S), int(sym), int(sector == "X"), file=f)
    for row in A:
        for a in row:
            print(len(a), *a, file=f)
    for row in sorted(S):
        print(len(row), *row, file=f)
