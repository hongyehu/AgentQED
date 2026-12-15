import sys,json,time,hashlib,subprocess,os
from pathlib import Path
from sweep import digest
def sweep(exe,cut,cap,stop,t,maxsize,style,floor,start,end,step,data,folder):
    cov=f'cover{t}_{maxsize}.dat'
    if not Path(cov).exists():
        from covers import generate
        generate(t,maxsize,cov)
    root=Path(folder);root.mkdir(exist_ok=True);deps=[digest(v) for v in [data,'flats.dat',cov,exe]]
    for i in range(start,end,step):
        j=min(i+step,end);key=root/f'c_{cut}_{stop}_{t}_{maxsize}_{style}_{floor}_{i}_{j}.json'
        if key.exists():
            r=json.loads(key.read_text());assert r['inputs']==deps and r['cap']==cap;continue
        a=time.monotonic();r=subprocess.run([exe,data,'flats.dat',str(cut),str(i),str(j),str(maxsize),str(cap),cov,str(style),str(stop),str(floor)],text=True,capture_output=True,check=True)
        outputs=[json.loads(v) for v in r.stdout.strip().splitlines()];res=outputs[-1];assert res['status'] in ['EXCLUDED','WITNESS']
        seconds=round(time.monotonic()-a,3)
        obj=dict(cut=cut,cap=cap,stop=stop,t=t,maxsize=maxsize,style=style,floor=floor,start=i,end=j,inputs=deps,verdict=res,seconds=seconds,stats=r.stderr,executable=exe)
        if len(outputs)>1:
            obj['bonus']=outputs[0];p=root/f'candidate_{cut}_{style}_{i}.json';p.write_text(json.dumps(outputs[0]));subprocess.run(['python','record.py',str(p)],check=True)
        k=key.with_suffix('.tmp');k.write_text(json.dumps(obj));k.replace(key);print(i,j,seconds,res['status'],flush=True)
        if res['status']=='WITNESS':break
if __name__=='__main__':sweep(sys.argv[1],*map(int,sys.argv[2:12]),*sys.argv[12:])
