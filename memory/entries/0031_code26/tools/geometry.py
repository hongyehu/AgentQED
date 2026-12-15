"""Check the coordinate model and count Tanner polygons with three variable vertices."""
import json
import sys
from itertools import combinations
from prep_cert import torus_shape, translate
def inspect(code):
    half=code['n']//2
    shape=torus_shape(code['n'],code['hx'])
    h,w=shape
    print('shape',shape)
    def swap(q):
        b,t=divmod(q,half)
        i,j=divmod(t,w)
        return (1-b)*half+(-i%h)*w+(-j%w)
    for s,t in [('hx','hz'),('hz','hx')]:
        rows=code[s]
        assert torus_shape(code['n'],rows)==shape
        assert {tuple(sorted(swap(q) for q in r)) for r in rows}=={tuple(sorted(r)) for r in code[t]}
        print("weight-six covering ruled out by divisibility", code["n"] % 6 != 0)
        cols=[[] for _ in range(2*half)]
        for i,r in enumerate(rows):
            for q in r: cols[q].append(i)
        assert all(len(c) == 3 for c in cols)
        adj=[{v for i in c for v in rows[i]}-{q} for q,c in enumerate(cols)]
        triples=sum(len(adj[q]&adj[p]) for q in range(len(adj)) for p in adj[q] if p>q)//3
        cycles=triples-20*len(rows) # each single check contributes C(6,3) spurious triangles
        print(s,'first row',[((q//half), *divmod(q%half,w)) for q in rows[0]],'hexagons',cycles)
if __name__=='__main__': inspect(json.load(open(sys.argv[1] if len(sys.argv)>1 else 'code.json')))
