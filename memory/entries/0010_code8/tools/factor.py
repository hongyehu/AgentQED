import json,sys,itertools
def kernel(columns):
    piv={}; bas=[]
    for i,h in enumerate(columns):
        w=1<<i
        while h and h.bit_length() in piv:
            v,u=piv[h.bit_length()];h^=v;w^=u
        if h:piv[h.bit_length()]=h,w
        else:bas.append(w)
    return bas
def bits(v):
    while v:
        q=(v&-v).bit_length()-1;yield q;v^=1<<q
def rotation(v,k,m):
    return ((v<<k)|(v>>(m-k))) & ((1<<m)-1)
def factors(c):
    m=c['n']//25
    h=[0]*(4*m)
    for r in range(3):
        for t in range(m):
            for q in c['hx'][(4*r)*m+t]:
                f,x=divmod(q,m)
                if f<16:
                    assert f%4==0
                    h[(f//4)*m+x]^=1<<(r*m+t)
    return h,m
if __name__=='__main__':
    h,m=factors(json.load(open('code.json'))); K=kernel(h);print('factor dim',len(K))
    for t in range(4):
        cols=[q for q in range(4*m) if q//m!=t]
        print('omit fibre',t,len(kernel([h[q] for q in cols])))
    with open('factor.dat','w') as o:
        print(len(K),4*m,file=o)
        for k in K: print(*(k>>(64*i)&(2**64-1) for i in range((4*m+63)//64)),file=o)
