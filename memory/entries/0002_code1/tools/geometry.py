import json, itertools, math, os, subprocess, sys
from collections import Counter
c=json.load(open('code.json'))
n=c['n']
L,remainder=divmod(n,512)
assert L>0 and remainder==0
def coords(b,s):
 a=[b&7,(b>>3)&7,b>>6]
 if s=='X':
  return tuple(sum(((a[j]>>i)&1)<<j for j in range(3)) for i in range(3))
 return tuple(a)
def load(s):
 rows=c['hx' if s=='Z' else 'hz']
 raw=[[None]*3 for _ in range(512)]
 qi=[None]*512
 for b in range(512):
  a=coords(b,s)
  qi[a[0]*64+a[1]*8+a[2]]=b
 for i in range(0,len(rows),L):
  for t in range(L):
   assert rows[i+t]==[(q//L)*L+(q+t)%L for q in rows[i]]
  ax,=[d for d in range(3) if len(set(coords(q//L,s)[d] for q in rows[i]))==8]
  for q in rows[i]:
   raw[q//L][ax]=(i//L,q%L)
 return qi,raw
def basis(s):
 bas={}
 for row in c['hz' if s=='Z' else 'hx']:
  v=sum(1<<q for q in row)
  while v and v.bit_length() in bas: v^=bas[v.bit_length()]
  if v:bas[v.bit_length()]=v
 return bas
def logical(support,bas):
 v=sum(1<<q for q in support)
 while v and v.bit_length() in bas: v^=bas[v.bit_length()]
 return bool(v)
def save(w,s,lower,method,guess=None):
 if os.path.exists('answer.json'):
  old=json.load(open('answer.json'))
  if old['d_upper']<=len(w) and old['d_lower']>=lower:return
  if old['d_upper']<len(w):return
  lower=max(old['d_lower'],lower)
 a=dict(d_upper=len(w),witness_sector=s,witness_support=sorted(w),d_lower=lower,certified=False,best_guess=guess or len(w),method=method)
 json.dump(a,open('answer.tmp','w'),indent=2)
 os.replace('answer.tmp','answer.json')
if __name__=='__main__':
 first = len(sys.argv) == 4 and sys.argv[1] == '--first'
 for s in ([sys.argv[2]] if first else ['Z','X']):
  qi,raw=load(s)
  bas=basis(s)
  counts=Counter()
  best=(int(sys.argv[3]) if first else 8*L)+1
  for pairs in itertools.product(itertools.combinations(range(8),2),repeat=3):
   b=[qi[i*64+j*8+k] for i,j,k in itertools.product(*pairs)]
   pot=[0]*8
   gcd=L
   for t in range(1,8):
    low=t&-t
    d=2-(low.bit_length()-1)
    prev=t^low
    pot[t]=(pot[prev]+raw[b[t]][d][1]-raw[b[prev]][d][1])%L
   for i in range(8):
    for d in range(3):
     j=i^(4>>d)
     gcd=math.gcd(gcd,pot[i]-pot[j]+raw[b[j]][d][1]-raw[b[i]][d][1])
   w=8*L//gcd
   counts[w]+=1
   if w<best:
    supp=[L*q+(v+t)%L for q,v in zip(b,pot) for t in range(0,L,gcd)]
    if logical(supp,bas):
     verdict=json.loads(subprocess.check_output(['kit','verify','code.json','--sector',s,'--support',','.join(map(str,supp))]))
     assert verdict['nontrivial_logical'] and verdict['weight']==w
     if first:
      print(json.dumps(dict(status='WITNESS',weight=w,support=sorted(supp))))
      sys.exit(0)
     best=w
     save(supp,s,8,'Each nonempty coordinate slice has even incidence in a simple bipartite graph, so contains at least four qubits. Each occupied qubit requires a partner in another slice, proving weight at least eight in both sectors. The witness was obtained by lifting a two-by-two-by-two coordinate box and checked by binary row reduction.')
     print(s,w,pairs,flush=True)
  if not first: print(s,counts,flush=True)
 if first: print(json.dumps(dict(status='NO_BOX')))
