"""Rebuild both controls and check the full solver, including candidate-guided endpoint searches."""
import json,sys,subprocess,os,tempfile
from pathlib import Path
from generic import search
from prep_cert import prepare
def out(*args,**kw):return json.loads(subprocess.check_output(list(map(str,args)),**kw).splitlines()[-1])
def check(source,answer):
 root=Path(__file__).resolve().parent;c=json.loads(source.read_text());a=json.loads(answer.read_text())
 with tempfile.TemporaryDirectory() as td:
  t=Path(td);out('kit','sym',source,'-o',t/'sym');p=json.loads((t/'sym').read_text())['exchange']
  assert sorted(p)==list(range(c['n']))
  for u,v in [('hx','hz'),('hz','hx')]:assert {tuple(sorted(p[q] for q in r))for r in c[u]}=={tuple(sorted(r))for r in c[v]}
  bin=t/'solver';subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp','-DDEPTH=2','-DGAP=4','-DHGAP=2',str(root/'solver.cpp'),'-o',str(bin)],check=True)
  def exact(src,sector,w,guide=None):
   prepare(json.loads(src.read_text()),sector,t/'data')
   with (t/'data').open() as f:return out(bin,w,*([guide]if guide else []),stdin=f,env=dict(os.environ,OMP_NUM_THREADS='1' if guide else '8',SHARDS='1',SHARD='0'))
  def verify(src,sector,v):
   (t/'w').write_text(json.dumps(v['support']));r=out('kit','verify',src,'--sector',sector,'--support','@'+str(t/'w'));assert r['nontrivial_logical'] and r['weight']==v['weight']
  for sec in ['X','Z']:
   f=t/('control_'+sec+'.json');ctrl=out('kit','control',source,'--sector',sec,'--sym',t/'sym','-o',f)
   for src in [source,f]:
    for w in [4,6]:
     v=exact(src,sec,w);g=search(json.loads(src.read_text()),sec,w);assert (v['status']=='WITNESS')==(g is not None);print(sec,src.name,w,v['status'],flush=True)
   v=exact(f,sec,ctrl['planted_weight']);assert v['status']=='WITNESS';verify(f,sec,v)
   g=search(json.loads(f.read_text()),sec,ctrl['planted_weight']);assert g is not None;verify(f,sec,dict(weight=len(g),support=g));print(sec,'both planted searches verified',v['weight'],flush=True)
   w=set(a['witness_support'] if sec==a['witness_sector'] else [p[q]for q in a['witness_support']])
   st=list(map(set,c['h'+sec.lower()]));score=lambda v:(len(v),sum(i<c['n']//2 for i in v))
   while True:
    best=min((w^r for r in st),key=score)
    if score(best)>=score(w):break
    w=best
   g=t/'guide';g.write_text(' '.join(map(str,w)));v=exact(source,sec,a['d_upper'],g)
   assert v['status']=='WITNESS' and v['weight']<=a['d_upper'];verify(source,sec,v);print(sec,'guided exact endpoint',v['weight'],flush=True)
if __name__=='__main__':check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
