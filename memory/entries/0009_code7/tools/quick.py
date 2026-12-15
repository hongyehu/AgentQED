"""Rebuild a cylinder-shortened logical from the given matrices, optionally transporting it through a checked exchange."""
import contextlib,json,sys,subprocess
from pathlib import Path
from cylinder import sample
def quick(source,sector,cutoff):
 c=json.loads(Path(source).read_text())
 if len(c['hx'])!=len(c['hz']) or len(c['hx'])!=4*(c['n']//10):return None
 with contextlib.redirect_stdout(sys.stderr):sample(c,'Z',1035,5,1034)
 w=json.loads(Path('cyl_best.json').read_text())
 if sector=='X':
  subprocess.run(['kit','sym',source,'-o','exchange.json'],stdout=sys.stderr,check=True)
  p=json.loads(Path('exchange.json').read_text())['exchange']
  if sorted(p)!=list(range(c['n'])):return None
  for u,v in [('hx','hz'),('hz','hx')]:
   if {tuple(sorted(p[q] for q in r)) for r in c[u]}!={tuple(sorted(r))for r in c[v]}:return None
  w=sorted(p[q] for q in w)
 Path('candidate.json').write_text(json.dumps(w))
 out=json.loads(subprocess.check_output(['kit','verify',source,'--sector',sector,'--support','@candidate.json']))
 if out['nontrivial_logical'] and out['weight']==len(w)<=cutoff:return w
 return None
if __name__=='__main__':
 w=quick(sys.argv[1],sys.argv[2],int(sys.argv[3]))
 if w is not None:print(json.dumps(dict(status='WITNESS',weight=len(w),support=w)))
