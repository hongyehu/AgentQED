"""Small covering designs for the 45 parity-check positions."""
from itertools import combinations,product
from functools import lru_cache
from math import comb,prod
import sys,collections,random,json,time
@lru_cache(None)
def masks(n,k):
    return [sum(1<<j for j in c) for c in combinations(range(n),k)]
@lru_cache(None)
def orb(x,n):
    a=(1<<n)-1
    return min(((x<<j)&a)|(x>>(n-j)) for j in range(n))
@lru_cache(None)
def design(n,k,a,cyc):
    if a==n:return [(1<<n)-1]
    if k==0:return [(1<<a)-1]
    if k==a:return sorted({orb(x,n) if cyc else x for x in masks(n,k)})
    # Explicitly cover all k-subsets, identifying rotations only in the distinguished residue.
    targets={};inc=[];family=masks(n,a)
    for f in family:
        bits=[j for j in range(n) if f>>j&1];out=set()
        for c in combinations(bits,k):
            x=sum(1<<j for j in c);x=orb(x,n) if cyc else x
            out.add(targets.setdefault(x,len(targets)))
        inc.append(out)
    rem=set(targets.values());chosen=[]
    import heapq
    h=[(-len(S),i) for i,S in enumerate(inc)];heapq.heapify(h)
    while rem:
        old,i=heapq.heappop(h);score=len(inc[i]&rem)
        if score<-old:heapq.heappush(h,(-score,i));continue
        assert score;chosen.append(family[i]);rem.difference_update(inc[i])
    return chosen
def compositions(g,n,k):
    if not g:
        if k==0:yield ()
    else:
        for h in range(max(0,k-(g-1)*n),min(n,k)+1):
            for rest in compositions(g-1,n,k-h):yield (h,)+rest
def models(K,z,g,n):
    # In the extension of an occupied support to exactly K positions, choose the least cyclic rotation of its counts.
    for c in compositions(g,n,K):
        if c!=min(c[i:]+c[:i] for i in range(g)):continue
        @lru_cache(None)
        def best(i,slack,anchor):
            if i==g:return (1,()) if not anchor else (1e100,())
            opts=[]
            for r in range(min(slack,n-c[i])+1):
                for use in range(anchor+1):
                    count=len(design(n,c[i],c[i]+r,use))
                    nsub,plan=best(i+1,slack-r,anchor-use)
                    opts.append((count*nsub,((c[i],c[i]+r,use),)+plan))
            return min(opts)
        cnt,plan=best(0,z-K,1);yield cnt,plan
if __name__=='__main__' and sys.argv[1]!='export':
    g=int(sys.argv[1]);n=45//g
    for w in map(int,sys.argv[2:]):
        for z in (22,23,24,25):
            if w//2>z:continue
            cnt=sum(c for c,_ in models(w//2,z,g,n))
            print(g,w,z,cnt,flush=True)

def export(K,z,path,g=5):
    n=45//g
    pats={}
    plans=[]
    for count,spec in models(K,z,g,n):
        plan=[]
        for group,(k,a,anc) in enumerate(spec):
            label=(k,a,anc)
            if label not in pats:pats[label]=len(pats)
            plan.append((pats[label],group))
        plans.append(plan)
    with open(path,'w') as f:
        print(g,n,K,z,len(pats),len(plans),file=f)
        for label in pats:
            l=design(n,*label)
            print(*label,len(l),*l,file=f)
        for plan in plans:print(*(x for pair in plan for x in pair),file=f)

if __name__=='__main__' and sys.argv[1]=='export':
    export(*map(int,sys.argv[2:4]),sys.argv[4])
