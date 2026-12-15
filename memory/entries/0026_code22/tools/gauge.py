"""Recover the two voltage graphs and check the entire cyclic product presentation."""
import json,sys,collections
from itertools import product

def load(code,L=64):
 c=json.load(open(code)) if isinstance(code,str) else code
 n=c['n']; m=int((n//(2*L))**0.5); assert n==2*m*m*L
 edge={}; rows={}
 for side in ('hx','hz'):
  assert len(c[side])==m*m*L
  for v in range(m*m):
   i,j=divmod(v,m)
   x,y=(i,m+j) if side=='hx' else (m+i,j)
   first=c[side][v*L]
   for t in range(L):
    assert set(c[side][v*L+t])=={q//L*L+(q+t)%L for q in first}
   for q in first:
    b,h=divmod(q//L,m*m); a,d=divmod(h,m)
    u,vv=(m+a,m+d) if b==0 else (a,d)
    assert (u==x)!=(vv==y)
    edge[x,y,u,vv]=q%L;edge[u,vv,x,y]=(-q)%L
  rows[side]=None
 N=2*m
 def tree(graph):
  p=[-1]*N; Q=[0];p[0]=0
  for a in Q:
   for b in sorted(graph[a]):
    if p[b]==-1:p[b]=a;Q.append(b)
  assert len(Q)==N
  return p,Q
 X=[{u for u in range(N) if (x,0,u,0) in edge} for x in range(N)]
 Y=[{v for v in range(N) if (0,y,0,v) in edge} for y in range(N)]
 px,ox=tree(X);py,oy=tree(Y);g={(0,0):0}
 for y in oy[1:]:g[0,y]=(g[0,py[y]]+edge[0,py[y],0,y])%L
 for y in oy:
  for x in ox[1:]:g[x,y]=(g[px[x],y]+edge[px[x],y,x,y])%L
 A={};B={}
 for (x,y,u,v),a in edge.items():
  can=(g[x,y]+a-g[u,v])%L
  F,key=(A,(x,u)) if y==v else (B,(y,v))
  assert F.setdefault(key,can)==can
 assert len(edge)==N*(len(A)+len(B))
 return m,L,g,A,B

def kernel(cols):
 piv={};K=[]
 for i,h in enumerate(cols):
  v=1<<i
  while h and h.bit_length() in piv:
   a,b=piv[h.bit_length()];h^=a;v^=b
  if h:piv[h.bit_length()]=h,v
  else:K.append(v)
 return K

def factor(F,m,L,tr=False):
 return [sum(1<<(r*L+(t+F[p,q])%L) for r in range(m) for p,q in [(m+c,r) if not tr else (c,m+r)] if (p,q) in F) for c in range(m) for t in range(L)]

if __name__=='__main__':
 m,L,g,A,B=load(sys.argv[1])
 for name,F in [('A',A),('B',B)]:
  for i in range(m):print(name,i,[(j,F[i,m+j])for j in range(m) if (i,m+j) in F])
  for tr in [False,True]:
   for l in (1,2,4,8,16,32,64):
    h=factor(F,m,l,tr);K=kernel(h);print(name,tr,l,'k',len(K),'basis weights',[k.bit_count() for k in K])
