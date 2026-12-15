"""Read the supplied CSS presentation, validate the patch geometry and construct logical tests."""
from algebra import *
def prepare(code,sector):
 c=json.load(open(code))
 R,S,C,T,G=setup(c,sector)
 n=c['n']; N=len(R)//18
 assert n==36*N and len(R)==18*N and all(len(r)==9 for r in R)
 qs=[[] for _ in range(n)]
 for l in range(2):
  assert sorted(q for g in G[l] for q in g)==list(range(n))
  for t,g in enumerate(G[l]):
   h=[mask(j for j in range(9) if q in R[(9*l+j)*N+t]) for q in g]
   assert len(g)==36 and min(h)>0 and len(set(h))==36
   for q,syn in zip(g,h):qs[q].extend([t,syn])
 # ker(S) / rows(R) is the full dual logical space; its evaluations separate every logical coset.
 col=[0]*n
 for j,r in enumerate(S):
  for q in r:col[q]|=1<<j
 p=rref(map(mask,R));dual=[]
 for v in kernel(range(n),col):
  y=red(v,p)
  if y:p[y.bit_length()-1]=y;dual.append(v)
 assert len(dual)==n-len(T)-len(rref(map(mask,R)))
 print(n,N,len(dual))
 for q,item in enumerate(qs):
  print(*item,mask(i for i,v in enumerate(dual) if v>>q&1))
if __name__=='__main__':prepare(*sys.argv[1:])
