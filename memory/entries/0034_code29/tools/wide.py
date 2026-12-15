"""Arbitrary-width form of the patch shortening search, used above the SIMD packing limit."""
from algebra import *
from functools import reduce
from operator import xor

def wide(c,sector,w):
    R,S,C,T,G=setup(c,sector)
    n=c['n']
    count=len(G[0])
    for layer,groups in enumerate(G):
        assert sorted(q for group in groups for q in group)==list(range(n))
        for t,group in enumerate(groups):
            col=[mask(j for j in range(9) if q in R[(9*layer+j)*count+t]) for q in group]
            assert len(group)==36 and min(col)>0 and len(set(col))==36
    k=min(count,w//3)
    blocks=[[mask(g) for g in groups] for groups in G]
    regions=[[sum(z) for z in itertools.combinations(side,k)] for side in blocks]
    for a in regions[0]:
        for b in regions[1]:
            K=kernel(bits(a&b),C)
            # Echelon reduction modulo the stabilizers is a linear quotient map.
            logical={};trivial=[]
            for v in K:
                label=v
                for j in sorted(T,reverse=True):
                    if label>>j&1:label^=T[j]
                while label and label.bit_length() in logical:
                    l,y=logical[label.bit_length()];label^=l;v^=y
                if label:logical[label.bit_length()]=label,v
                else:trivial.append(v)
            if not logical:continue
            used=[0]
            for v in trivial:used.append(used[-1]|v)
            def visit(x,t):
                if (x&~used[t]).bit_count()>w:return None
                if x.bit_count()<=w:return list(bits(x))
                if t:return visit(x,t-1) or visit(x^trivial[t-1],t-1)
            representatives=[v for _,v in logical.values()]
            for size in range(1,len(representatives)+1):
                for choice in itertools.combinations(representatives,size):
                    hit=visit(reduce(xor,choice),len(trivial))
                    if hit:return hit
    return None

if __name__=='__main__':
    from upper import find
    c=json.load(open(sys.argv[1]));sector=sys.argv[2];w=int(sys.argv[3])
    # A positive return from a shortened subproblem is already a valid full-code witness.
    hit=find(c,sector,w,1200)
    if hit is None:hit=wide(c,sector,w)
    print(json.dumps(dict(status='EXCLUDED') if hit is None else dict(status='WITNESS',weight=len(hit),support=hit)))
