#!/usr/bin/env python3
"""Check that the code files embedded in the Lean project (verification/lean/data/codeN.json) hold the
same code as the solver's input files (codes/bench5/code1..5.json, codes/open/code6..30.json).

The Lean certificates (Cert03.lean, Cert04.lean) embed the files in verification/lean/data/, and the
checkers read only the fields "n", "hx" and "hz" of whatever file they are given.  The files in
data/ carry only these fields (and "schema", "name").  The files in codes/ also carry a description
("meta").  This script compares n, then hx and hz row by row, in order.

  python3 compare_inputs.py [ROOT]          ROOT = release root (default: two levels above this file)

code24r.json (a relabelled copy of code24) is not compared here: the checker check24r tests that it
is a relabelling of code24 (see README.md).
"""
import glob
import json
import os
import sys

root = sys.argv[1] if len(sys.argv) > 1 else os.path.normpath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
data = os.path.join(root, 'verification', 'lean', 'data')
ok = True
for path in sorted(glob.glob(os.path.join(data, 'code*.json')), key=lambda p: (len(p), p)):
    name = os.path.basename(path)[:-5]
    if not name[4:].isdigit():
        continue
    i = int(name[4:])
    src = os.path.join(root, 'codes', 'bench5' if i <= 5 else 'open', name + '.json')
    if not os.path.exists(src):
        print(f'{name}: {os.path.relpath(src, root)} not found')
        ok = False
        continue
    a, b = json.load(open(path)), json.load(open(src))
    same = all(a[k] == b[k] for k in ('n', 'hx', 'hz'))
    print(f'{name}: n, hx, hz of verification/lean/data/{name}.json and {os.path.relpath(src, root)}: '
          + ('identical' if same else 'DIFFERENT'))
    ok &= same
print('ALL IDENTICAL' if ok else 'FAILED')
