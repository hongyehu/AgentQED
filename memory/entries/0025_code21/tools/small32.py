"""Complete the weight-32 triple/four-event cases whose main affine flat needs no shortening."""
import json,os,subprocess,time
from pathlib import Path
from sweep import digest
from hunt_rows import consider
def run():
 src=Path('fused.cpp').read_text()
 before='int size=jobs[i].groups[jobs[i].anchor].size(),n=coverMasks[size].size();'
 assert src.count(before)==1
 src=src.replace(before,before+'\n        if(size>21)continue; // This separate ledger covers exactly flats of size at most 21.')
 Path('small32.cpp').write_text(src);subprocess.run(['g++','-O3','-march=native','-fopenmp','-std=c++17','small32.cpp','-o','small32'],check=True)
 sizes=[row.count(i) for row in Path('flats.dat').read_text().splitlines() for i in '0123']
 assert len(sizes)==31372
 out=Path('proof32_small');out.mkdir(exist_ok=True)
 for mode,t in [(7,13),(8,12)]:
  checked=0
  for i in range(0,31372,1024):
   j=min(31372,i+1024);path=out/f'm{mode}_{i}_{j}.json';cv=f'cover{t}_21.dat'
   inputs=[digest(v) for v in ['small32','Z.dat','flats.dat',cv]]
   if path.exists():r=json.loads(path.read_text());assert r['inputs']==inputs
   else:
    p=subprocess.run(['./small32','Z.dat','flats.dat','32',str(i),str(j),'21','32',cv,str(mode),'32','0'],text=True,capture_output=True,check=True)
    y=json.loads(p.stdout.splitlines()[-1])
    if y['status']=='WITNESS':consider(y);return
    assert y['status']=='EXCLUDED'
    n=sum(s<=21 for s in sizes[i:j]);assert f'subblocks {n} ' in p.stderr
    r=dict(mode=mode,start=i,end=j,eligible=n,verdict=y,inputs=inputs,stats=p.stderr.strip())
    tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(r));tmp.replace(path)
   checked+=r['eligible'];print(mode,i,j,r['eligible'],flush=True)
  assert checked==sum(s<=21 for s in sizes);print('complete on small flats',mode,checked,flush=True)
if __name__=='__main__':run()
