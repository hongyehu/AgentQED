import json,sys,os
from geometry import c,basis,logical
a=json.load(open('answer.json'))
for s in ['Z','X']:
 if os.path.exists('hit'+s):
  h=json.load(open('hit'+s))
  assert len(set(h))==len(h) and logical(h,basis(s))
  u=set(h)
  assert all(len(u.intersection(r))%2==0 for r in c['hx' if s=='Z' else 'hz'])
  if len(h)<a['d_upper']:a.update(d_upper=len(h),witness_sector=s,witness_support=sorted(h))
a['d_lower']=max(a['d_lower'],int(sys.argv[1]))
a['best_guess']=a['d_upper']
a['certified']=a['d_lower']==a['d_upper']
assert a['d_lower']<=a['d_upper']
a['method']=('In each sector, each coordinate slice of a kernel support is an even bipartite graph and decomposes into edge-disjoint simple cycles. An exhaustive search covered two occupied slices by paired-edge parity branching, and three or more by extending a shortest slice cycle through outstanding cross-slice checks, excluding every logical through weight %d. Both sectors have only even-weight kernel words. '%(a['d_lower']-2))+('The witness came from lifting a coordinate box and was verified by syndrome and stabilizer row reduction.' if a['d_upper']==32 else 'The cycle search found the witness, verified by syndrome and stabilizer row reduction.')
json.dump(a,open('answer.tmp','w'),indent=2)
os.replace('answer.tmp','answer.json')
print(a['d_lower'],a['d_upper'])
