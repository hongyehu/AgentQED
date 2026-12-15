"""Construct reproducible covering designs on small affine flats by recursive splitting."""
import itertools as I,math,functools,sys
from functools import lru_cache as cache
@cache(None)
def little():
    result={}
    with open("little.dat") as f:
        for line in f:
            n,k,t,num,*b=map(int,line.split());assert len(b)==num;result[n,k,t]=tuple(b)
    return result
def masks(n,k):
    for p in I.combinations(range(n),k):yield sum(1<<j for j in p)
@cache(None)
def tiny(n,k,t):
    target=list(masks(n,t));index={v:i for i,v in enumerate(target)};cand=list(masks(n,k));cover=[]
    for b in cand:
        pts=[i for i in range(n) if b>>i&1]
        z=bytearray((len(target)+7)//8)
        for s in I.combinations(pts,t):
            j=index[sum(1<<v for v in s)];z[j//8]|=1<<(j%8)
        cover.append(int.from_bytes(z,'little'))
    left=(1<<len(target))-1;out=[]
    while left:
        j=max(range(len(cand)),key=lambda j:(cover[j]&left).bit_count())
        out.append(cand[j]);left&=~cover[j]
    return out
@cache(None)
def plan(n,k,t):
    if t<0 or t>k or k>n or t>n:return (10**21,None)
    if k==n or t==0:return 1,('one',)
    if t==k:return math.comb(n,t),('all',)
    if t==1:return (n+k-1)//k,('onepoint',)
    best=(math.comb(n,t),('extend',))
    if (n,k,t) in little():
        z=len(little()[n,k,t])
        if z<best[0]:best=(z,('little',))
    if n<=12 and (n,k,t) not in little():
        p=tiny(n,k,t)
        if len(p)<best[0]:best=(len(p),('tiny',))
    for g in (2,3,4):
        ng=(n+g-1)//g;kg=k//g
        if kg>=t:
            v=plan(ng,kg,t)[0]
            if v<best[0]:best=(v,('groups',g,ng,kg))
    # For transversals of t pairs, choose one vertex in (2t-k) specified pairs.
    if k==2*t-2 and t>=2:
        ng=(n+1)//2
        v=math.comb(ng,t-1)+4*math.comb(ng,t)
        if v<best[0]:best=(v,('trans',))
    for a in range(1,n//2+1):
        if a<=0 or a>=n:continue
        b=n-a;lo=max(0,t-b);hi=min(t,a)
        dp={hi+1:(0,())}
        for l in range(hi,lo-1,-1):
            val=(10**20,())
            for h in range(l,hi+1):
                for ka in range(max(h,k-b),min(a,k-(t-l))+1):
                    cost=plan(a,ka,h)[0]*plan(b,k-ka,t-l)[0]+dp[h+1][0]
                    if cost<val[0]:val=(cost,((ka,h,t-l),)+dp[h+1][1])
            dp[l]=val
        if dp[lo][0]<best[0]:best=(dp[lo][0],('split',a,dp[lo][1]))
    return best
@cache(None)
def construction(n,k,t):
    count,alg=plan(n,k,t);op=alg[0];s=set()
    def add(x):
        while x.bit_count()<k:x|=(~x)&(x+1)
        assert x<1<<n and x.bit_count()==k;s.add(x)
    if op=='one':add((1<<k)-1)
    elif op in ('all','extend'):
        for x in masks(n,t):add(x)
    elif op=='onepoint':
        for j in range(0,n,k):add(((1<<min(k,n-j))-1)<<j)
    elif op=='little':s.update(little()[n,k,t])
    elif op=='tiny':s.update(tiny(n,k,t))
    elif op=='split':
        _,a,parts=alg
        for ka,ta,tb in parts:
            for u in construction(a,ka,ta):
                for v in construction(n-a,k-ka,tb):add(u|(v<<a))
    elif op=='groups':
        _,g,ng,kg=alg
        for z in construction(ng,kg,t):add(sum(1<<i for i in range(n) if (z>>(i//g))&1))
    elif op=='trans':
        ng=(n+1)//2
        for z in masks(ng,t-1):add(sum(1<<i for i in range(n) if z>>(i//2)&1))
        for z in masks(ng,t):
            sel=[i for i in range(n) if z>>(i//2)&1]
            a,b=[j for j in range(ng) if z>>j&1][:2]
            for x,y in I.product(range(2),repeat=2):add(sum(1<<i for i in sel if i!=2*a+x and i!=2*b+y))
    assert len(s)<=count;return tuple(sorted(s))
def generate(t,k,out):
    from collections import Counter
    sizes=Counter(v.strip().count(c) for v in open('flats.dat') for c in '0123')
    total=0
    with open(out,'w') as f:
        print(t,k,file=f)
        for n,m in sorted(sizes.items()):
            c=construction(n,min(n,k),min(n,t))
            print(n,len(c),file=f)
            for x in c:print(x,file=f)
            total+=m*len(c);print(n,len(c),plan(n,min(n,k),min(n,t))[1][0],flush=True)
    print('weighted blocks',total,flush=True)
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
