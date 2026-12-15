"""Find the lightest pure-slice logical in a supplied sector by Gray enumeration."""
import sys,json
import numpy as np
from numba import njit
from numba.extending import intrinsic

@intrinsic
def popcount(typingctx,x):
    def emit(context,builder,sig,args):
        return builder.ctpop(args[0])
    return x(x),emit

@njit
def light(basis, nontrivial):
    best=200; found=-1
    a=np.uint64(0); b=np.uint64(0); rem=0
    for i in range(1,1<<len(basis)):
        p=0; z=i
        while not(z&1): p+=1;z>>=1
        a^=basis[p,0];b^=basis[p,1];rem^=nontrivial[p]
        w=int(popcount(a)+popcount(b))
        if rem and w<best:best=w;found=i^(i>>1)
    return best,found

def insert(v,table):
    while v and v.bit_length() in table:v^=table[v.bit_length()]
    if v:table[v.bit_length()]=v
    return v

def reduce_full(v,piv):
    for p in sorted(piv,reverse=True):
        if v>>(p-1)&1:v^=piv[p]
    return v

def analyze(c,sector):
    H,S=(c['hx'],c['hz']) if sector=='Z' else (c['hz'],c['hx'])
    basis={}
    for row in S:insert(sum(1<<q for q in row),basis)
    m=c['n']//41; best=200; best_s=None
    for v in range(9):
        F=5 if v<5 else 4
        fs=[(i*5+v if sector=='Z' else v*5+i) if v<5 else 25+((v-5)*4+i if sector=='Z' else 4*i+v-5) for i in range(F)]
        qs=[f*m+t for f in fs for t in range(m)]
        piv={}; ker=[]
        for i,q in enumerate(qs):
            s=sum(1<<k for k,row in enumerate(H) if q in row); w=1<<i
            while s and s.bit_length() in piv:
                h,b=piv[s.bit_length()];s^=h;w^=b
            if s:piv[s.bit_length()]=s,w
            else:ker.append(w)
        remainders=[reduce_full(sum(1<<q for i,q in enumerate(qs) if w>>i&1),basis) for w in ker]
        # Pack coordinates in a basis of remainders; zero now means stabilization exactly.
        bp={}; coords=[]
        for rem in remainders:
            label=0
            while rem and rem.bit_length() in bp:
                s,b=bp[rem.bit_length()];rem^=s;label^=b
            if rem:
                b=1<<len(bp);bp[rem.bit_length()]=rem,b;label^=b
            coords.append(label)
        K=np.array([[w&((1<<64)-1),w>>64] for w in ker],dtype=np.uint64)
        weight,mask=light(K,np.array(coords,dtype=np.int64))
        print('slice',v,'kernel dimension',len(ker),'image dimension',len(bp),'minimum',weight,flush=True)
        if weight<best:
            best=weight; w=0
            for i,b in enumerate(ker):
                if mask>>i&1:w^=b
            best_s=[q for i,q in enumerate(qs) if w>>i&1]
    print(json.dumps(best_s))
    return best_s

if __name__=='__main__':
    s=analyze(json.load(open(sys.argv[1])),sys.argv[2])
    json.dump(s,open(sys.argv[3],'w'))
