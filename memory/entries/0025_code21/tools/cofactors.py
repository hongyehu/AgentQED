"""Enumerate five-fibre cofactors and their cyclic scalar multiples."""
import itertools as I,json,sys,subprocess
from upper import setup,voltage
def main():
 c=json.load(open('code.json'));m,col,syn,rem=setup(c,'Z');E=(-voltage(c,'Z'))%m
 mask=(1<<m)-1;best=1000
 def rot(v,t):return ((v<<t)&mask)^(v>>(m-t))
 def save(fib,vs):
  nonlocal best
  w=sum(v.bit_count() for v in vs)
  if w>=best:return
  x=sum(v<<(f*m) for f,v in zip(fib,vs))
  if not rem(x):return
  supp=[q for q in range(c['n']) if x>>q&1];json.dump(supp,open('algebra_best.json','w'));best=w
  print(w,fib,flush=True)
 D={}
 for t in I.combinations(range(12),4):
  d=0
  for p in I.permutations(t):d^=1<<(sum(int(E[i,j]) for i,j in enumerate(p))%m)
  D[t]=d
 print('minor weights',sorted({v.bit_count() for v in D.values()}),'zero',sum(x==0 for x in D.values()))
 cand=[]
 for f in I.combinations(range(12),5):
  vs=[D[f[:i]+f[i+1:]] for i in range(5)]
  save(f,vs);cand.append((f,vs))
  for t in range(1,(m+1)//2):
   save(f,[v^rot(v,t) for v in vs])
  # A cyclic difference has two antiderivatives. Adding an even number of whole fibres preserves the syndrome.
  inp=vs
  for i in range(4):
   if any(v.bit_count()%2 for v in inp):break
   xs=[]
   for v in inp:
    a=0;b=v
    for h in [1,2,4,8,16,32,64]:b^=b<<h
    xs.append(b&mask)
   y=sum(v<<(f0*m) for f0,v in zip(f,xs));sy=0
   for q in range(c['n']):
    if y>>q&1:sy^=syn[q]
   if sy not in (0,(1<<(4*m))-1):break
   parity=int(bool(sy));flip=[v.bit_count()>m//2 for v in xs]
   if sum(flip)%2!=parity:flip[min(range(5),key=lambda j:abs(2*xs[j].bit_count()-m))]^=1
   inp=[v^(mask if ff else 0) for v,ff in zip(xs,flip)];save(f,inp)
 print('best',best)
if __name__=='__main__':main()
