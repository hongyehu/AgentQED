import json,itertools,sys,numpy as np,random
from sympy.matrices.normalforms import hermite_normal_form
import sympy as sp
from upper import setup,voltage
from time import monotonic
def geom(c,sec):
 m=c['n']//10;F=voltage(c,sec);H=voltage(c,('X' if sec=='Z' else 'Z'));A=(F-F[0])%m;B=(H-F[0])%m;A=(A-A[:,:1])%m;B=(B-B[:,:1])%m;eq=[]
 for i,j in itertools.product(range(4),repeat=2):
  for f,g in itertools.combinations(range(10),2):
   if (A[i,f]-A[i,g]-B[j,f]+B[j,g])%m:continue
   q=[0]*63
   for h,k in [(f,1),(g,-1)]:
    if h:
     if i:q[9*(i-1)+h-1]+=k
     q[9*(3+j)+h-1]-=k
   eq.append(q)
 ns=sp.Matrix(eq).nullspace();S=sp.Matrix([[int(x*sp.ilcm(*[v.q for v in v0])) for x in v0]for v0 in ns]).lll()
 S=hermite_normal_form(S[:,:27]).inv()*S[:,:27];S=S.lll()
 ids=S.rref()[1];raw=A[1:,1:].ravel();a=(sp.Matrix([int(raw[i]) for i in ids]).T*S[:,ids].inv_mod(m))%m
 assert all((int(x)-int(y))%m==0 for x,y in zip(a*S,raw))
 E=np.zeros((4,10,3),int);E[1:,1:]=np.array(S.T,int).reshape(3,9,3)
 Eclean=E-E.mean(1)[:,None,:];mu=-Eclean.mean(0);diff=Eclean+mu
 metric=np.linalg.inv(np.linalg.cholesky(diff.reshape(-1,3).T@diff.reshape(-1,3)/40)).T
 return np.array(a,int).ravel(),E,mu,F[0],metric
def winding(c,sec,s):
 a,E,mu,off,metric=geom(c,sec);m=c['n']//10
 rows=c['hx' if sec=='Z' else 'hz'];s=set(s);adj={v:[] for v in s}
 for i,row in enumerate(rows):
  z=s.intersection(row)
  for q,h in itertools.permutations(z,2):adj[q].append((h,E[i//m,h//m]-E[i//m,q//m]))
 lift={};period=[]
 for q in s:
  if q in lift:continue
  queue=[q];lift[q]=np.zeros(3,int)
  for v in queue:
   for w,step in adj[v]:
    x=lift[v]+step
    if w not in lift:lift[w]=x;queue.append(w)
    elif (x!=lift[w]).any():period.append(tuple(x-lift[w]))
 print('a',a,'period lattice',hermite_normal_form(sp.Matrix(period).T).T if period else [],'periods',len(period))
def sample(c,sec,count,seed,only=None):
 m,col,syn,rem=setup(c,sec);n=c['n'];a,E,mu,off,metric=geom(c,sec)
 coords=np.array(list(itertools.product(range(-13,14),repeat=3)),int)
 res=coords@a%m;cycle=coords[res==0];cycle=cycle[np.any(cycle!=0,axis=1)]
 cycle=cycle[tuple([np.array([next(x for x in z if x)!=abs(next(x for x in z if x)) for z in cycle])])]
 dirs=cycle@metric;dirs=dirs[np.argsort(np.linalg.norm(dirs,axis=1))[:45]]
 fs=np.arange(n)//m;rng=np.random.default_rng(seed);rnd=random.Random(seed*3897);best=1000;start=monotonic()
 for rep in range(count):
  if rep%35==0:
   axis=dirs[rng.integers(0,rnd.choice([5,12,25,45]))];axis=axis/np.linalg.norm(axis)
   p=rng.normal(size=3);p=p-(p@axis)*axis;p/=np.linalg.norm(p);v=np.cross(p,axis)
   U=np.stack([axis*rnd.choice([.01,.08,.25,.45,.7,1]),p*np.exp(rng.uniform(-1.3,1.3)),v],axis=1)
   tr=metric@U;shift=rng.normal(0,.9,3)
   pts=coords@tr;dist=np.empty((10,m))
   for f in range(10):
    ds=np.linalg.norm(pts+(mu[f]-shift)@tr,axis=1);h=np.full(m,1e10);np.minimum.at(h,(res+off[f])%m,ds);dist[f]=h
   dist=dist.ravel();dist/=dist.mean()
  score=dist+rng.uniform(-1,1,n)*rnd.choice([.01,.05,.12,.22])+rng.uniform(-1,1,10)[fs]*rnd.choice([0,.08,.25,.4])
  if only is not None and rep!=only:continue
  basis={};words=[];k=0
  for h in score.argsort()[:850]:
   q=int(h);u=syn[q];x=1<<q
   while u and u.bit_length() in basis:
    p,b=basis[u.bit_length()];u^=p;x^=b
   if u:basis[u.bit_length()]=(u,x);continue
   k+=bool(rem(x));words.append(x)
   if k>=15:break
  words.sort(key=int.bit_count)
  for i,x in enumerate(words):
   for z in words[:i]:
    if (x^z).bit_count()<x.bit_count():x^=z
   words[i]=x
   if x.bit_count()<best and rem(x):
    best=x.bit_count();print(rep,best,round(monotonic()-start,2),flush=True);json.dump([q for q in range(n) if x>>q&1],open('cyl_best.json','w'))
if __name__=='__main__':
 c=json.load(open(sys.argv[1]))
 if len(sys.argv)==4:winding(c,sys.argv[2],json.load(open(sys.argv[3])))
 else:sample(c,sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
