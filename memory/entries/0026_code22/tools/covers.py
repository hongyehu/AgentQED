"""Exact covering-class test. Restrict to period two by full real rank at other frequencies."""
import sys,json
from gauge import load
from pysat.solvers import Solver
def rank(M,p):
 a=[r[:] for r in M];k=0
 for j in range(len(a[0])):
  piv=next((i for i in range(k,len(a)) if a[i][j]%p),None)
  if piv is None:continue
  a[k],a[piv]=a[piv],a[k];f=pow(a[k][j],-1,p);a[k]=[x*f%p for x in a[k]]
  for i in range(k+1,len(a)):
   z=a[i][j];a[i]=[(x-z*y)%p for x,y in zip(a[i],a[k])]
  k+=1
 return k
def main(path):
 c=json.load(open(path));m,L,g,A,B=load(c);p=257;w=next(x for x in range(1,p) if pow(x,L,p)==1 and pow(x,L//2,p)!=1)
 for F in (A,B):
  for t in range(1,L):
   if t==L//2:continue
   # A nonzero minor mod p certifies a nonzero determinant over the cyclotomic integers.
   M=[[pow(w,t*F[i,m+j],p) if (i,m+j) in F else 0 for j in range(m)] for i in range(m)]
   assert rank(M,p)==m
 for side in ('hx','hz'):
  inc=[[] for _ in range(c['n']//L*2)];k=len(c[side])//L*2
  for j in range(k):
   for q in c[side][j//2*L+j%2]:inc[q//L*2+q%2].append(j)
  assert all(len(v)==3 for v in inc)
  for nc in (1,3):
   with Solver(name='cadical195') as s:
    def one(v):
     s.add_clause(v)
     for a in range(len(v)):
      for b in range(a):s.add_clause([-v[a],-v[b]])
    for h in range(nc):
     for r in inc:one([1+h*k+i for i in r])
    if nc==3:
     for i in range(k):one([1+i+h*k for h in range(nc)])
    print(side,nc,s.solve())
if __name__=='__main__':main(sys.argv[1])
