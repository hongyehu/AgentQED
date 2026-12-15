"""Build shortened classical cycle codes and tag generators modulo stabilizers."""
import itertools
import json
import sys

def reduce(v,d):
    while v and v.bit_length() in d: v ^= d[v.bit_length()]
    return v

def make(code,sector,output='shortened.dat'):
    rows,stabs=(code['hx'],code['hz']) if sector=='Z' else (code['hz'],code['hx'])
    n=code['n']; m=n//10
    init=[0]*n;d={}
    for i,r in enumerate(rows):
        for q in r:init[q]|=1<<i
    for r in stabs:
        v=reduce(sum(1<<q for q in r),d)
        if v:d[v.bit_length()]=v
    # Fully eliminate every pivot, giving a linear quotient signature.
    def signature(v):
        for k in sorted(d,reverse=True):
            if (v>>(k-1))&1:v^=d[k]
        return v
    sig=[signature(1<<q) for q in range(n)]
    sectors=[]
    for nf in range(4,9):
        for fs in itertools.combinations(range(10),nf):
            if not any(f<5 for f in fs) or not any(f>=5 for f in fs):continue
            qs=[q for f in fs for q in range(f*m,(f+1)*m)]
            piv={};words=[];labels=[];labelbasis={}
            for l,q in enumerate(qs):
                s=init[q];v=1<<l;h=sig[q]
                while s and s.bit_length() in piv:
                    a,b,c=piv[s.bit_length()];s^=a;v^=b;h^=c
                if s:piv[s.bit_length()]=(s,v,h)
                else:
                    words.append(v);z=0
                    while h:
                        k=h.bit_length()
                        if k not in labelbasis:labelbasis[k]=h,1<<len(labelbasis)
                        a,b=labelbasis[k];z^=b;h^=a
                    labels.append(z)
            if labelbasis:sectors.append((fs,words,labels))
    with open(output,'w') as f:
        print(m,len(sectors),file=f)
        for fs,words,labels in sectors:
            print(len(fs),*fs,len(words),file=f)
            for v,z in zip(words,labels):
                # A linear compression can lose heuristic hits on high-dimensional controls.
                # Every returned candidate is subsequently checked against the original matrices.
                tag=0
                while z:
                    tag^=z&((1<<64)-1)
                    z>>=64
                print(tag,*[(v>>i)&((1<<64)-1) for i in range(0,len(fs)*m,64)],file=f)

if __name__=='__main__':
    source=sys.argv[1] if len(sys.argv)>1 else 'code.json'
    sector=sys.argv[2] if len(sys.argv)>2 else 'Z'
    output=sys.argv[3] if len(sys.argv)>3 else 'shortened.dat'
    make(json.load(open(source)),sector,output)
