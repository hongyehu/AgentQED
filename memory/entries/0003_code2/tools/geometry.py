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
def boxes_by_weight(sector, limit):
    points, offsets = load(sector)
    buckets = {}
    counts = Counter()
    for pairs in itertools.product(itertools.combinations(range(8), 2), repeat=3):
        corners = [points[64*x+8*y+z] for x,y,z in itertools.product(*pairs)]
        potential = [0]*8
        for corner in range(1, 8):
            bit = corner & -corner
            axis = 3 - bit.bit_length()
            parent = corner ^ bit
            potential[corner] = (potential[parent] + offsets[corners[corner]][axis][1]
                                 - offsets[corners[parent]][axis][1]) % L
        # Tree potentials determine transport; all remaining discrepancies generate the subgroup.
        step = L
        for i in range(8):
            for axis in range(3):
                j = i ^ (4 >> axis)
                delta = potential[i]-potential[j] + offsets[corners[j]][axis][1]-offsets[corners[i]][axis][1]
                step = math.gcd(step, delta)
        weight = 8*L//step
        counts[weight] += 1
        if weight <= limit:
            buckets.setdefault(weight, []).append((pairs, corners, potential, step))
    return counts, buckets


def lightest_box(sector, limit):
    counts, buckets = boxes_by_weight(sector, limit)
    stabilizers = basis(sector)
    for weight, candidates in sorted(buckets.items()):
        for pairs, corners, potential, step in candidates:
            support = sorted(L*q+(t+i)%L for q,t in zip(corners,potential) for i in range(0,L,step))
            if logical(support, stabilizers):
                result = json.loads(subprocess.check_output([
                    'kit', 'verify', 'code.json', '--sector', sector, '--support', ','.join(map(str,support))]))
                assert result['nontrivial_logical'] and result['weight'] == weight
                return counts, pairs, support
    return counts, None, None


if __name__ == '__main__':
    first = len(sys.argv) == 4 and sys.argv[1] == '--first'
    for sector in ([sys.argv[2]] if first else ['X','Z']):
        limit = int(sys.argv[3]) if first else 8*L
        counts, pairs, support = lightest_box(sector, limit)
        if first:
            if support:
                print(json.dumps(dict(status='WITNESS', weight=len(support), support=support)))
            else:
                print(json.dumps(dict(status='NO_BOX')))
        else:
            if support:
                save(support,sector,8,'Every nonempty support occupies at least two slices, each containing a cycle of length at least four. The verified witness lifts a two-by-two-by-two coordinate box.')
                print(sector, len(support), pairs, flush=True)
            print(sector, counts, flush=True)
