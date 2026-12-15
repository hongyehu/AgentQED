"""Find compact cycles by eliminating columns in a geometric order, modulo the actual stabilizers."""
import itertools,sys,json,random
import numpy as np
from time import monotonic
def setup(c,sec):
 n=c['n'];m=n//10
 rows=c['hx' if sec=='Z' else 'hz'];st=c['h'+sec.lower()]
 col=[[] for i in range(n)]
 for i,r in enumerate(rows):
  for q in r:col[q].append(i)
 syn=[sum(1<<r for r in rs) for rs in col]
 basis={}
 def rem(v):
  while v and v.bit_length() in basis:v^=basis[v.bit_length()]
  return v
 for r in st:
  v=rem(sum(1<<q for q in r))
  if v:basis[v.bit_length()]=v
 return m,col,syn,rem
def voltage(c,sec):
 m=c['n']//10
 return np.array([[q%m for q in r] for r in c['hx' if sec=='Z' else 'hz'][::m]])
def band(c,sec):
 # Gauge changes of the four check origins can put the four incidences of each qubit near one another on the circle.
 E=voltage(c,sec);m=c['n']//10
 rng=np.random.default_rng(42);result=[]
 for a in range(1,(m+1)//2):
  base=(-a*E)%m
  def cost(pos):
   v=np.sort((base[None,:,:]+pos[:,:,None])%m,axis=1)
   gaps=np.diff(v,axis=1,append=v[:,:1]+m);sp=m-gaps.max(axis=1);return sp.sum(axis=1)
  best=2000
  for rep in range(10):
   p=rng.integers(m,size=4);p-=p[0];p%=m
   for _ in range(6):
    saved=p.copy()
    for j in rng.permutation([1,2,3]):
     z=np.tile(p,(m,1));z[:,j]=np.arange(m);v=cost(z);p[j]=np.argmin(v)
    if (p==saved).all():break
   w=cost(p[None,:])[0]
   if w<best:best=w;save=p.copy()
  result.append((int(best),a,save.tolist()))
 return sorted(result)
def main(c,s,rounds):
 m,col,syn,rem=setup(c,s);n=len(col);rng=np.random.default_rng(193);rnd=random.Random(8392)
 bandfile='bands_'+s+'.json'
 try:bands=json.load(open(bandfile))
 except FileNotFoundError:
  bands=band(c,s);json.dump(bands,open(bandfile,'w'));print('best band spans',bands[:5],flush=True)
 check=np.array(col);fs=np.arange(n)//m;ts=np.arange(n)%m
 best=10000;bestspan=10000;start=monotonic()
 for rep in range(rounds):
  opt=rep%max(5,min(24,len(bands)))
  cost,a,p=bands[opt];p=np.array(p)
  # Intersect arcs on all four check classes. Random offsets and fibre handicaps vary the shortened code.
  spread=rnd.choice([0,3,8,15,25]);p=p+rng.integers(-spread,spread+1,size=4)
  d=np.abs((check%m*a+p[check//m]+m//2)%m-m//2)
  score=d.max(axis=1)+rng.uniform(-1,1,size=n)*rnd.choice([1,4,8,15])+rng.uniform(-1,1,size=10)[fs]*rnd.choice([0,4,12,20])
  order=score.argsort()
  piv={};words=[];trivial=[]
  for v in order[:650]:
   q=int(v);u=syn[q];x=1<<q
   while u and u.bit_length() in piv:
    h,b=piv[u.bit_length()];u^=h;x^=b
   if u:piv[u.bit_length()]=u,x;continue
   if rem(x):words.append(x)
   else:trivial.append(x)
   if len(words)>15:break
  trial=words+trivial
  for i in range(len(trial)):
   for j in range(i+1):
    x=trial[i]^(trial[j] if j<i else 0);w=x.bit_count()
    if w<best and rem(x):
     best=w;print(rep,best,round(monotonic()-start,2),flush=True);json.dump([q for q in range(n) if x>>q&1],open('upper_best.json','w'))
if __name__=='__main__':main(json.load(open(sys.argv[1])),sys.argv[2],int(sys.argv[3]))
