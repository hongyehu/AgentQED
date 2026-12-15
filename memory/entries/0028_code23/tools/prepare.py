import igraph as ig
import json,sys
from collections import Counter

def rank(rows):
    piv={}
    for a in rows:
        while a and a.bit_length() in piv:a^=piv[a.bit_length()]
        if a:piv[a.bit_length()]=a
    return len(piv)

def prepare(path,side):
    c=json.load(open(path)); L=c['n']//5
    ck,st=(c['hx'],c['hz']) if side=='Z' else (c['hz'],c['hx'])
    assert c['n']==5*L and len(ck)==2*L
    layers=[]
    for rows in (ck[:L],ck[L:]):
        qs=sorted({q for r in rows for q in r if q<4*L})
        assert len(qs)==2*L
        v=qs+list(range(4*L,5*L))
        index={q:i for i,q in enumerate(v)}
        small=[sorted(index[q] for q in r) for r in rows]
        assert all(len(row)==9 and len(set(row))==9 for row in small)
        assert set(Counter(q for r in small for q in r).values())=={3}
        layers.append((v,small))
    pure=[[q for q in r if q<2*L] for r in layers[0][1]]
    assert pure==[[q for q in r if q<2*L] for r in layers[1][1]]
    # No nonzero stabilizer is supported in the first private layer: puncturing preserves its rank.
    mask=sum(1<<q for q in layers[0][0][:2*L]);sts=[sum(1<<q for q in r) for r in st]
    assert rank(sts)==rank([v&~mask for v in sts])
    g=ig.Graph(n=3*L,edges=[(2*L+i,q) for i,r in enumerate(pure) for q in r])
    gens=g.automorphism_group(color=[0]*L+[1]*L+[2]*L)
    uf=list(range(2*L))
    def root(i):
        while i!=uf[i]:uf[i]=uf[uf[i]];i=uf[i]
        return i
    for p in gens:
        for i,r in enumerate(pure):assert sorted(p[q] for q in r)==pure[p[2*L+i]-2*L]
        for i in range(2*L):
            a,b=root(i),root(p[i]);uf[max(a,b)]=min(a,b)
    # A nonempty word entirely within the second private block is impossible when it has full column rank.
    no_second=rank([sum(1<<(q-L) for q in r if q>=L) for r in pure])==L
    roots=sorted(set(root(i) for i in range(L if no_second else 2*L)))
    def shift(q,s):return q//L*L+(q%L+s)%L
    rows=[set(map(tuple,map(sorted,M))) for M in (ck,st)]
    step=next((s for s in [L//4,L//2] if s>0 and L%s==0 and all(all(tuple(sorted(shift(q,s) for q in r)) in S for r in S) for S in rows)),L)
    print(L,len(st),step,len(roots));print(*roots)
    for qs,small in layers:
        print(*qs)
        for row in small:print(*row)
    for r in st:print(len(r),*r)
if __name__=='__main__':prepare(*sys.argv[1:])
