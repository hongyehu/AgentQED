"""Checkpoint completed erasure-cover jobs. Each decision is tied to its inputs."""
import sys,os,time,json,subprocess,hashlib
from pathlib import Path
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def run(mode,cut,first,last,step,dat,folder,extra=0):
    folder=Path(folder);folder.mkdir(exist_ok=True)
    exe='./flatsearch' if mode=='flat' else './domain';geom='flats.dat' if mode=='flat' else 'hyper.dat'
    footprint=[digest(dat),digest(geom),digest(exe)]
    for i in range(first,last,step):
        j=min(last,i+step);key=folder/f'{mode}_{cut}_{i}_{j}.json'
        if key.exists():
            old=json.loads(key.read_text());assert old['inputs']==footprint and old['extra']==extra;continue
        if mode=='flat':args=[exe,dat,geom,str(cut),str(i),str(j),str(22),str(extra or cut)]
        else:
            assert j==i+1;args=[exe,str(cut),Path(geom).read_text().splitlines()[i]]
        start=time.monotonic()
        with open(dat) as f:r=subprocess.run(args,stdin=f,capture_output=True,text=True,check=True)
        verdict=json.loads(r.stdout.splitlines()[-1]);assert verdict['status'] in ['EXCLUDED','WITNESS']
        t=round(time.monotonic()-start,3)
        tmp=key.with_suffix('.tmp');tmp.write_text(json.dumps(dict(mode=mode,cut=cut,start=i,end=j,extra=extra,inputs=footprint,verdict=verdict,seconds=t,stats=r.stderr)));tmp.replace(key)
        print(mode,i,j,t,verdict['status'],flush=True)
        if verdict['status']=='WITNESS':break
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:6]),*sys.argv[6:8],int(sys.argv[8]) if len(sys.argv)>8 else 0)
