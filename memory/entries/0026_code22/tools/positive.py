"""Try input-derived light witnesses. Only return after testing both binary defining conditions."""
import json,sys,contextlib,io
from upper import load,prep,adjust,integrate,support
import random
def decide(path,sector,W):
 c=json.load(open(path))
 if len(c['hx'])!=len(c['hz']):return
 try:m,L,g,A,B=load(c)
 except (AssertionError,IndexError,KeyError,ValueError):return
 if L!=64 or m!=15:return
 checks,stabs=(c['hx'],c['hz']) if sector=='Z' else (c['hz'],c['hx'])
 basis=None
 def valid(S):
  nonlocal basis
  S=set(S)
  if any(sum(q in S for q in r)%2 for r in checks):return False
  if basis is None:
   basis={}
   for r in stabs:
    v=sum(1<<q for q in r)
    while v and v.bit_length() in basis:v^=basis[v.bit_length()]
    if v:basis[v.bit_length()]=v
  v=sum(1<<q for q in S)
  while v and v.bit_length() in basis:v^=basis[v.bit_length()]
  return bool(v)
 for p in (2,1,4):
  n=L//p;rng=random.Random(41473)
  pools=[list(prep(F,m,L,p,tr)) for F,tr in ((A,sector=='X'),(B,sector=='Z'))]
  for k in range(1,n//2+1,2):
   parts=[]
   for pool,F,tr in zip(pools,[A,B],[sector=='X',sector=='Z']):
    items=[]
    for ids,E in pool:
     cost,x=adjust(ids,E,n,k,10,rng)
     items.append((len(ids),cost,integrate(F,m,L,p,tr,k,ids,x)))
    parts.append(items)
   for u,ca,a in parts[0]:
    for v,cb,b in parts[1]:
     if u*cb+v*ca>max(W+48,260):continue
     S=support(sector,m,L,g,a,b)
     if S and len(S)<=W and valid(S):return S
if __name__=='__main__':
 s=decide(sys.argv[1],sys.argv[2],int(sys.argv[3]))
 if s:print(json.dumps(dict(status='WITNESS',weight=len(s),support=s)))
