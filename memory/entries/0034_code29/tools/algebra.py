import json,sys,itertools,random,time
def bits(x):
 while x:
  a=x&-x;yield a.bit_length()-1;x^=a
def mask(ls): return sum(1<<i for i in ls)
def red(x,piv):
 while x and (i:=x.bit_length()-1) in piv:x^=piv[i]
 return x
def rref(words):
 p={}
 for x in words:
  x=red(x,p)
  if x:p[x.bit_length()-1]=x
 return p
def kernel(U,cols):
 p={};out=[]
 for i in U:
  x,y=cols[i],1<<i
  while x and (j:=x.bit_length()-1) in p:
   a,b=p[j];x^=a;y^=b
  if x:p[x.bit_length()-1]=x,y
  else:out.append(y)
 return out
def setup(c,s):
 R,S=(c['hx'],c['hz']) if s=='Z' else (c['hz'],c['hx'])
 C=[0]*c['n']
 for i,r in enumerate(R):
  for q in r:C[q]^=1<<i
 T=rref(map(mask,S));N=len(R)//18
 G=[[sorted(set().union(*(R[(9*l+j)*N+t] for j in range(9)))) for t in range(N)] for l in range(2)]
 return R,S,C,T,G
