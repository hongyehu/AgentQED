"""Search for logicals supported in one block or invariant under a torus translation."""
from itertools import combinations
from collections import defaultdict
import json
import sys

def basis(words):
    pivots = {}
    for x in words:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return pivots

def nontrivial(x, pivots):
    while x and x.bit_length() in pivots:
        x ^= pivots[x.bit_length()]
    return bool(x)

def xor_bits(indices):
    x = 0
    for i in indices:
        x ^= 1 << i
    return x

def bits(word):
    while word:
        b = word & -word
        yield b.bit_length()-1
        word ^= b

def search(code, sector, rows, cols, cutoff):
    n=code["n"]
    assert n == 2*rows*cols
    checks,stabs=(code['hx'],code['hz']) if sector=='Z' else (code['hz'],code['hx'])
    stab = basis(xor_bits(r) for r in stabs)
    H=[0]*n
    for i,r in enumerate(checks):
        for q in r:
            H[q] |= 1<<i
    best=None
    def consider(word):
        nonlocal best
        k=word.bit_count()
        if (best is None or k<best.bit_count()) and nontrivial(word,stab):
            best=word
            print("constructed weight",k,file=sys.stderr)
    for start in (0,n//2):
        piv={}
        kernel=[]
        for q in range(start,start+n//2):
            x,word=H[q],1<<q
            while x and x.bit_length() in piv:
                a,b=piv[x.bit_length()]
                x^=a
                word^=b
            if x:
                piv[x.bit_length()]=x,word
            else:
                kernel.append(word)
        if len(kernel)>20: continue
        word=0
        for i in range(1,1<<len(kernel)):
            word ^= kernel[(i&-i).bit_length()-1]
            consider(word)
    # Partition the torus into orbits of every distinct cyclic subgroup of order >= 5.
    # A periodic support of weight <= cutoff uses at most cutoff/order whole orbits.
    subgroups=set()
    for di in range(rows):
        for dj in range(cols):
            i=j=0
            subgroup=[]
            while (i,j) not in subgroup:
                subgroup.append((i,j))
                i,j=(i+di)%rows,(j+dj)%cols
            if len(subgroup)>=5:
                subgroups.add(tuple(sorted(subgroup)))
    for group in sorted(subgroups,key=lambda g:-len(g)):
        order=len(group)
        quota=cutoff//order
        if quota==0: continue
        orbits=[]
        syndromes=[]
        seen=0
        for q in range(n):
            if seen>>q&1: continue
            b,x=divmod(q,n//2)
            i,j=divmod(x,cols)
            orbit=xor_bits(b*(n//2)+(i+a)%rows*cols+(j+d)%cols for a,d in group)
            syn=0
            for v in bits(orbit):syn^=H[v]
            orbits.append(orbit)
            syndromes.append(syn)
            seen |= orbit
        # Split an orbit subset in two. Equal partial syndromes give a kernel word.
        table=defaultdict(list)
        for k in range((quota+1)//2+1):
            for ids in combinations(range(len(orbits)),k):
                syn=mask=0
                for i in ids:
                    syn^=syndromes[i]
                    mask|=1<<i
                for other in table.get(syn,()):
                    used=other^mask
                    if used.bit_count()<=quota:
                        word=0
                        for i in bits(used):word|=orbits[i]
                        consider(word)
                table[syn].append(mask)
    return list(bits(best)) if best else None

if __name__=='__main__':
    print(json.dumps(search(json.load(open(sys.argv[1])),sys.argv[2],*map(int,sys.argv[3:]))))
