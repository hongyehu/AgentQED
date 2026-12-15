"""Independently audit a five-residue shortening cover generated for this instance."""
import sys
from itertools import product

def audit(path):
    with open(path) as f:
        groups,n,k,cap,pats,plans=map(int,f.readline().split())
        assert groups*n==45
        desc=[]
        for _ in range(pats):
            t,a,anchor,length,*blocks=map(int,f.readline().split())
            assert len(blocks)==length and all(b.bit_count()==a for b in blocks)
            allowed=set()
            for b in blocks:
                for j in range(n if anchor else 1):
                    v=((b<<j)&((1<<n)-1))|(b>>(n-j))
                    x=v
                    while True:
                        if x.bit_count()==t:allowed.add(x)
                        if x==0:break
                        x=(x-1)&v
            assert all(mask in allowed for mask in range(1<<n) if mask.bit_count()==t)
            desc.append((t,a,anchor))
        shapes=set()
        for _ in range(plans):
            vals=list(map(int,f.readline().split()))
            ps,gs=vals[::2],vals[1::2]
            assert sorted(gs)==list(range(groups)) and sum(desc[p][1] for p in ps)<=cap
            assert sum(desc[p][2] for p in ps)<=1
            counts=[0]*groups
            for p,g in zip(ps,gs):counts[g]=desc[p][0]
            assert sum(counts)==k
            for s in range(groups):shapes.add(tuple(counts[s:]+counts[:s]))
        assert not f.read().strip()
    for c in product(range(n+1),repeat=groups):
        if sum(c)==k:assert c in shapes
    print(f'Verified all {len(shapes)} occupancy shapes, {pats} local designs, and {plans} products for K={k}.')
if __name__=='__main__':audit(sys.argv[1])