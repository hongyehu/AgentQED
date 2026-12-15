"""Validate both product arrays and extract the polynomial entries from the supplied sector."""
import json
from pathlib import Path
from itertools import product

def trans(q,m):
    f,t=divmod(q,m)
    if f<49: return m*(7*(f%7)+f//7)+t
    i,j=divmod(f-49,3)
    return m*(49+3*j+i)+t

def geom(path,sector):
    c=json.loads(Path(path).read_text())
    m=c['n']//58
    assert c['n']==58*m and sector in ('Z','X')
    h,s=(c['hx'],c['hz']) if sector=='Z' else (c['hz'],c['hx'])
    norm=(lambda q:q) if sector=='Z' else (lambda q:trans(q,m))
    H={tuple(sorted(map(norm,row))) for row in h}
    S={tuple(sorted(map(norm,row))) for row in s}
    # Reconstruct the check indexed by t=0 from the presentation's first row in each group.
    A=[[[q%m for q in sorted(map(norm,h[(7*r)*m if sector=='Z' else r*m])) if q//m==7*i] for i in range(7)] for r in range(3)]
    expected={tuple(sorted([m*(7*i+j)+(t+a)%m for i in range(7) for a in A[r][i]]
                        +[m*(49+3*r+i)+(t-a)%m for i in range(3) for a in A[i][j]]))
                     for r,j,t in product(range(3),range(7),range(m))}
    assert expected==H
    full={tuple(sorted(trans(q,m) for q in row)) for row in H}
    assert S<=full
    return m,A,S,full,norm

def kernel(cols):
    bas=[];piv={}
    for i,v in enumerate(cols):
        u=1<<i
        while v and v.bit_length() in piv:
            a,b=piv[v.bit_length()];v^=a;u^=b
        if v:piv[v.bit_length()]=v,u
        else:bas.append(u)
    return bas

def bits(v):
    while v:
        b=v&-v;yield b.bit_length()-1;v^=b

def cols(A,p):
    c=[]
    for i in range(7):
        for t in range(p):
            v=0
            for r in range(3):
                for a in A[r][i]:v ^= 1<<(r*p+(t-a)%p)
            c.append(v)
    return c

if __name__=='__main__':
    import sys
    m,A,S,full,norm=geom(sys.argv[1],'Z')
    m,B,T,fullT,norm=geom(sys.argv[1],'X')
    print('A=',A,'exchange',A==B and full==S and fullT==T)
    for p in [k for k in range(1,m+1) if m%k==0]:
        h=cols(A,p);print(p,len(h),len(kernel(h)))
