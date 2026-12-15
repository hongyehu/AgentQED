#!/usr/bin/env python3
"""Facts about the input files that the reviewed rules assume but the solver's programs do not test.

1. hx . hz^T = 0 over GF(2) for code1..code30 (needed by the stabilizer-majority rules:
   C1-R7, C8-R4, C9-R4 and their analogues).  Checked exactly: every pair of an X row and
   a Z row that share a qubit must share an even number.
2. Rows have no repeated qubit, and every entry is below n.
3. code8, code9, code11, code12, code13: transposing both fibre arrays at fixed fibre position maps the set of hx
   rows onto the set of hz rows (needed to transfer code8's Z-sector exclusion to X: C8-R3).

Single-threaded.  Usage:

  python3 input_facts.py [ROOT] [code1 code2 ...]

ROOT is the release root (default: two levels above this file); the files read are
ROOT/codes/bench5/code1..5.json and ROOT/codes/open/code6..30.json.  With code names, only these.
"""
import json, sys, os
from collections import Counter

args = sys.argv[1:]
root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
if args and not args[0].startswith('code'):
    root = args.pop(0)
paths = {f'code{i}': f'codes/bench5/code{i}.json' for i in range(1, 6)}
paths.update({f'code{i}': f'codes/open/code{i}.json' for i in range(6, 31)})
if args:
    paths = {k: v for k, v in paths.items() if k in args}

def commutes(hx, hz, n):
    zrows_of = [[] for _ in range(n)]
    for k, row in enumerate(hz):
        for q in row:
            zrows_of[q].append(k)
    bad = 0
    for row in hx:
        c = Counter()
        for q in row:
            c.update(zrows_of[q])
        bad += sum(1 for v in c.values() if v % 2)
    return bad

def transpose_perm(n, L, a, b):
    """U = a x a fibres (row-major), then V = b x b fibres, each of length L."""
    assert n == L * (a * a + b * b)
    p = [0] * n
    for i in range(a):
        for j in range(a):
            for t in range(L):
                p[L * (a * i + j) + t] = L * (a * j + i) + t
    off = L * a * a
    for i in range(b):
        for j in range(b):
            for t in range(L):
                p[off + L * (b * i + j) + t] = off + L * (b * j + i) + t
    return p

ok = True
for name, rel in paths.items():
    d = json.load(open(os.path.join(root, rel)))
    n, hx, hz = d['n'], d['hx'], d['hz']
    rep = sum(len(set(r)) != len(r) for r in hx + hz)
    rng = sum(1 for r in hx + hz for q in r if not 0 <= q < n)
    bad = commutes(hx, hz, n) if rng == 0 else -1
    line = f'{name}: n={n} |hx|={len(hx)} |hz|={len(hz)} odd-overlap pairs={bad} rows with repeats={rep} out-of-range={rng}'
    shapes = {'code8': (35, 4, 3), 'code9': (21, 5, 4), 'code11': (45, 9, 5), 'code12': (91, 7, 3), 'code13': (75, 7, 3)}
    if name in shapes:
        L, a, b = shapes[name]
        p = transpose_perm(n, L, a, b)
        X = {frozenset(r) for r in hx}; Z = {frozenset(r) for r in hz}
        pX = {frozenset(p[q] for q in r) for r in hx}; pZ = {frozenset(p[q] for q in r) for r in hz}
        ex = (pX == Z and pZ == X and len(X) == len(hx) and len(Z) == len(hz))
        line += f' transpose exchanges row sets={ex}'
        ok &= ex
    ok &= (bad == 0 and rep == 0 and rng == 0)
    print(line, flush=True)
print('ALL OK' if ok else 'FAILED')
