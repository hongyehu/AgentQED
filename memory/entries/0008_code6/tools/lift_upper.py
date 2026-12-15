"""Lift sparse field symbols through the five scalar circulants."""
import itertools
import json
import subprocess
import sys

code = json.load(open(sys.argv[1] if len(sys.argv) > 1 else 'code.json'))
m = 127
M = (1 << m) - 1
def rot(u,s):
    s %= m
    return ((u << s) & M) | (u >> (m-s))
def positions(x):
    return [i for i in range(m) if x >> i & 1]
def basis(cols):
    d = {}
    ker = [0]
    for i,x in enumerate(cols):
        v = 1 << i
        while x and x.bit_length() in d:
            a,b = d[x.bit_length()]
            x ^= a
            v ^= b
        if x: d[x.bit_length()] = x,v
        else: ker += [v ^ a for a in ker]
    return d,ker
A = [[(q//m,(-q)%m) for q in row if q < 5*m] for row in code['hx'][::m]]
b = sum(1 << ((-q)%m) for q in code['hx'][0] if q>=5*m)
D,K = basis([rot(b,i) for i in range(m)])
def divide(x):
    v = 0
    while x and x.bit_length() in D:
        a,c = D[x.bit_length()]
        x ^= a
        v ^= c
    return x,v
def shortest(x):
    rem,v=divide(x)
    assert not rem
    return min((v ^ c for c in K),key=int.bit_count)
# The remainder modulo the primitive b labels all nonzero symbols by a monomial.
def mod(x):
    while x.bit_length()>=b.bit_length():
        x ^= b << (x.bit_length()-b.bit_length())
    return x
exp={mod(1<<i):1<<i for i in range(m)}
exp[0]=0
assert len(exp)==128
cols=[]
for j in range(5):
    for k in range(7):
        cols.append(sum(mod(rot(1<<k,s))<<(7*i) for i,row in enumerate(A) for jj,s in row if jj==j))
_,outer=basis(cols)
seen=set()
def find():
    best=(10000,[])
    for word in outer[1:]:
        u=[exp[(word>>(7*j))&127] for j in range(5)]
        shift=next(x.bit_length()-1 for x in u if x)
        u=tuple(rot(x,-shift) for x in u)
        if u in seen: continue
        seen.add(u)
        v=[shortest(rot(u[j],s)^rot(u[k],t)^rot(u[l],r)) for ((j,s),(k,t),(l,r)) in A]
        bits=u+tuple(v)
        wt=sum(map(int.bit_count,bits))
        if wt < best[0]:
            best=wt,[i*m+k for i,x in enumerate(bits) for k in positions(x)]
    return best
if __name__=='__main__':
    w,s=find()
    print('projective outer words',len(seen),'best weight',w)
    json.dump(s,open('liftZ.json','w'))
