"""Validate the block-affine lift and determine a free cyclic action on the actual rows."""
import json, sys, math
def prepare(path,sector,out):
    d=json.load(open(path));n=d['n'];p=n//12
    h,s=(d['hx'],d['hz']) if sector=='Z' else (d['hz'],d['hx'])
    assert sector in ('X','Z') and n==12*p and len(h)==3*p
    maps=[]
    for j in range(3):
        for b in range(12):
            a=(h[j*p+1][b]-h[j*p][b])%p;o=h[j*p][b]%p
            assert math.gcd(a,p)==1 and all(h[j*p+i][b]==b*p+(a*i+o)%p for i in range(p))
            maps.append((a,o))
    assert all(len(row)==12 and all(q//p==b for b,q in enumerate(row)) for row in s+h)
    # Affine position maps commuting with every syndrome incidence preserve the three classes.
    # On the stabilizer side also verify the entire surviving row set, including deletions.
    st={tuple(row) for row in s}
    candidates=[]
    for a in range(1,p):
        if math.gcd(a,p)!=1:continue
        for o in range(p):
            if all(((a-1)*v-(u-1)*o)%p==0 for u,v in maps):
                cyc=[0];x=o
                while x:cyc.append(x);x=(a*x+o)%p
                if len(cyc)>1:candidates.append((len(cyc),a,o))
    for order,a,o in sorted(candidates,reverse=True)+[(1,1,0)]:
        perm=[(a*t+o)%p for t in range(p)]
        if any(tuple(q//p*p+perm[q%p] for q in row) not in st for row in s):continue
        orb=[];seen=set()
        for t in range(p):
            if t in seen:continue
            L=[];v=t
            while v not in seen:L.append(v);seen.add(v);v=perm[v]
            orb.append(L)
        if all(len(L)==order for L in orb):break
    with open(out,'w') as f:
        print(n,len(h),len(s),order,file=f)
        for row in h+s:print(*row,file=f)
        print(*perm,file=f)
if __name__=='__main__':prepare(*sys.argv[1:])
