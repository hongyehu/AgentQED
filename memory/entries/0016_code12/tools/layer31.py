import subprocess,struct,os,json,sys
from pathlib import Path
env=dict(os.environ,OMP_NUM_THREADS='48',TRACK_UPPER=str(json.load(open('answer.json'))['d_upper']))
def go(tag,args,extras={},limit=170):
    f=Path(tag+'.log')
    if f.exists() and f.read_text().splitlines()[-1:] in (['EXCLUDED_DOMAINS'],['PENDING'],['PENDING_PLANES'],['PLANES_COMPLETE'],['SPARSE_EXCLUDED']):return f.read_text().splitlines()[-1]
    with f.open('w') as out:
        p=subprocess.run(args,stdout=out,stderr=subprocess.STDOUT,env={**env,**extras},timeout=limit,check=True)
    lines=f.read_text().splitlines();print(tag,lines[-2:],flush=True);return lines[-1]
for r in (1,2):
    prefix=f'b31r{r}';caps=['2' if i<r else '-1' for i in range(3)]
    verdict=go(prefix+'plane',['./planes','sector.data','31','tuned31.dat','73',str(r)],
        dict(BAD_INPUT=prefix+'.hard',MONO_BASE='30',PLANE_PHASE='planes',PAIR_CUT='45',PAIR_OUTPUT=prefix+'.pending',LOW_ENGINE='1'))
    if verdict=='PENDING_PLANES':
        go(prefix+'tailfilter',['./tail_filter','sector.data','31',prefix+'.pending',prefix+'.rest',str(r),*caps,'140','0.48'])
for r,ref in enumerate(['refined31.r0','b31r1.hard','b31r2.hard']):
    prefix=f'b31r{r}';buf=Path(ref).read_bytes();n=struct.unpack('7i',buf[:28])[-1];assert len(buf)==28+128*n
    Path(prefix+'.directdom').write_bytes(struct.pack('i',n)+b''.join(buf[28+128*j+16:28+128*(j+1)] for j in range(n)))
    caps=['0' if i<r else '2' for i in range(3)]
    go(prefix+'directfilter',['./tail_filter','sector.data','31',prefix+'.directdom',prefix+'.directrest',str(r),*caps,'140','0.35'],limit=200)
go('w31zero',['./window','sector.data','31','bank.dat','0','7','3','0','1','3'])
