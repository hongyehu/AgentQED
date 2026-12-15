"""Construct mixed cycles by integrating two sparse lifted classical boundaries."""
import json,sys,itertools,random,collections,math
from gauge import load,kernel,factor
def ones(v):
 while v:
  t=v&-v;yield t.bit_length()-1;v^=t
def span(K):
 w=[0]
 for k in K:w.extend([v^k for v in w])
 return w
def prep(F,m,L,p,tr):
 cols=factor(F,m,p,tr);K=kernel(cols)
 for w in sorted(span(K)[1:],key=int.bit_count):
  if w.bit_count()>13:break
  inds=list(ones(w))
  if min(inds)%p and p>1:continue
  adj=collections.defaultdict(list)
  for l,h in enumerate(inds):
   i,t=divmod(h,p);x=i if tr else m+i
   for y in range(m) if not tr else range(m,2*m):
    if (x,y) in F:
     z=t+F[x,y];adj[y%m,z%p].append((l,z//p))
  E=[]
  for k,pp in adj.items():
   assert len(pp)==2
   (i,di),(j,dj)=pp;E.append((i,j,di-dj))
  yield inds,E
def adjust(inds,E,n,k,trials,rng):
 nn=len(inds);nbr=[[] for _ in inds]
 for i,j,d in E:
  nbr[i].append((j,-d*k%n));nbr[j].append((i,d*k%n))
 D=[min(i,n-i) for i in range(n)]
 best=10**6
 for h in range(trials):
  x=[None]*nn; order=list(range(nn));rng.shuffle(order)
  for root in order:
   if x[root]!=None:continue
   x[root]=0;front=[(root,j,d) for j,d in nbr[root]]
   while front:
    l=rng.randrange(len(front)); i,j,d=front[l];front[l]=front[-1];front.pop()
    if x[j]!=None:continue
    x[j]=(x[i]-d)%n;front.extend((j,u,dd) for u,dd in nbr[j] if x[u]==None)
  for rep in range(8):
   ch=False;rng.shuffle(order)
   for i in order:
    ys=[(x[j]+d)%n for j,d in nbr[i]]
    a=x[i];b=min([a]+ys,key=lambda v:sum(D[(v-y)%n] for y in ys))
    if a!=b:x[i]=b;ch=True
   if not ch:break
  cost=sum(D[(x[i]-x[j]+d*k)%n] for i,j,d in E)
  if cost<best:best=cost;bx=x
 return best,bx
def integrate(F,m,L,p,tr,k,inds,x):
 n=L//p;step=pow(k,-1,n)*p;src=[0]*m;dst=[0]*m
 for h,v in zip(inds,x):
  i,t=divmod(h,p);z=(t+p*v*pow(k,-1,n))%L;src[i]^=1<<z
  a=i if tr else m+i
  for b in range(m) if not tr else range(m,2*m):
   if (a,b) in F:dst[b%m]^=1<<((z+F[a,b])%L)
 out=[]
 for w in dst:
  mask=0
  for r in range(p):
   acc=0;part=0;whole=0
   for l in range(n):
    t=(r+l*step)%L;whole|=1<<t;acc^=w>>t&1;part|=acc<<t
   assert acc==0
   mask|=min((part,whole^part),key=int.bit_count)
  out.append(mask)
 return src,out
def conv(a,b,L):
 w=0
 for k in ones(a):w^=(b<<k|b>>(L-k))&((1<<L)-1)
 return w
def support(side,m,L,g,a,b):
 aa,da=a;bb,db=b
 U,V=( (aa,db),(da,bb)) if side=='Z' else ((da,bb),(aa,db))
 S=[]
 for h,(l,r) in enumerate((U,V)):
  for i,v in enumerate(l):
   for j,w in enumerate(r):
    for t in ones(conv(v,w,L)):
     S.append(((h*m+i)*m+j)*L+(t+g[(m+i,m+j) if h==0 else (i,j)])%L)
 return sorted(S)
def search(file,side,p,trials=8):
 m,L,g,A,B=load(file);n=L//p;rng=random.Random(41473)
 pools=[list(prep(F,m,L,p,tr)) for F,tr in ((A,side=='X'),(B,side=='Z'))]
 print('pools',list(map(len,pools)),flush=True)
 best=192; candidates=[]
 for k in range(1,n//2+1,2):
  lists=[]
  for pool,F,tr in zip(pools,[A,B],[side=='X',side=='Z']):
   items=[]
   for inds,E in pool:
    cost,x=adjust(inds,E,n,k,trials,rng)
    a=integrate(F,m,L,p,tr,k,inds,x);assert sum(w.bit_count() for w in a[1])==cost
    items.append((len(inds),cost,a))
   lists.append(items)
  for v,c,a in lists[0]:
   for u,d,b in lists[1]:
    if v*d+u*c>max(260,best+48):continue
    S=support(side,m,L,g,a,b)
    if S and len(S)<=best:
     if len(S)<best:print('candidate',side,p,k,len(S),flush=True);best=len(S)
     candidates.append(S)
  with open('candidates_%s_%d.json'%(side,p),'w') as f:json.dump(sorted(candidates,key=len)[:200],f)
 return candidates
if __name__=='__main__':search(*sys.argv[1:3],int(sys.argv[3]),int(sys.argv[4]))
