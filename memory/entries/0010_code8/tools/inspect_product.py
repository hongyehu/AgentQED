"""Independent verification of the displayed cyclic product and exact cover obstruction."""
import collections
import itertools
import json
import sys
import sympy as sp
from factor import factors, kernel

c=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'code.json'))
n=c['n']; m=n//25
assert n==875
def tp(q):
    f,t=divmod(q,m)
    return m*(4*(f%4)+f//4 if f<16 else 16+3*((f-16)%3)+(f-16)//3)+t
assert {tuple(sorted(map(tp,h))) for h in c['hx']}=={tuple(sorted(h)) for h in c['hz']}
# Positive offsets of U in the check rows; binary polynomial multiplication in the syndrome uses their negatives.
ofs=[[[] for _ in range(4)] for _ in range(3)]
for r in range(3):
    for q in c['hx'][4*r*m]:
        if q<16*m: ofs[r][q//(4*m)].append(q%m)
for r,j,t in itertools.product(range(3),range(4),range(m)):
    a=[m*(4*i+j)+(t+s)%m for i in range(4) for s in ofs[r][i]]
    b=[m*(16+3*r+h)+(t-s)%m for h in range(3) for s in ofs[h][j]]
    assert sorted(a+b)==sorted(c['hx'][(4*r+j)*m+t])
print('check offsets',ofs)
for key in ['hx','hz']:
    H=c[key]
    M=sp.Matrix([[sum(q//m==f for q in row) for row in H[::m]] for f in range(25)])
    print(key,'cover coefficient and augmented ranks',M.rank(),M.row_join(sp.ones(25,1)*m).rank())
    support=list(map(set,H));inc=[[] for _ in range(n)]
    for i,row in enumerate(H):
        for q in row:inc[q].append(i)
    neighbors=[set(j for q in h for j in inc[q])-{i} for i,h in enumerate(H)]
    squares=sixes=0
    for i,nh in enumerate(neighbors):
        for j in nh:
            if i>=j:continue
            ij=support[i]&support[j];a=len(ij);squares+=a*(a-1)//2
            for k in nh&neighbors[j]:
                if j>=k:continue
                b=len(support[j]&support[k]);d=len(support[k]&support[i]);u=len(ij&support[k])
                sixes+=a*b*d-u*(a+b+d-2)
    print(key,'four- and six-cycles',squares,sixes)
h,m=factors(c)
print('length-140 kernel dimension',len(kernel(h)))
