"""Complete the pure proof by first using all three plane bounds, then imposing their joint fibre caps."""
import sys,os,subprocess,json,struct
from pathlib import Path
w=int(sys.argv[1]);cap=2*(w-30);assert w in (31,32,33)
env=dict(os.environ,OMP_NUM_THREADS=os.environ.get('QD_THREADS','48'),TRACK_UPPER=str(json.load(open('answer.json'))['d_upper']))
def run(tag,cmd,acceptable,config=None,timeout=250):
    f=Path(tag+'.log')
    if f.exists():
        old=f.read_text().splitlines()
        if old and old[-1] in acceptable:return old[-1]
    try:
        with f.open('w') as o:r=subprocess.run(cmd,stdout=o,stderr=subprocess.STDOUT,env={**env,**(config or {})},timeout=timeout)
    except subprocess.TimeoutExpired:print(tag,'TIMEOUT',flush=True);raise SystemExit(2)
    lines=f.read_text().splitlines();print(tag,lines[-3:],flush=True)
    if lines and lines[-1].startswith('{') and 'WITNESS' in lines[-1]:
        s=json.loads(lines[-1]);Path('boundary.support').write_text(json.dumps(s['support']));subprocess.run([sys.executable,'record.py','upper','boundary.support'],check=True);raise SystemExit(0)
    assert r.returncode==0 and lines and lines[-1] in acceptable
    return lines[-1]
def head(p):return struct.unpack('7i',Path(p).read_bytes()[:28])
refs=[]
for row in range(3):
    tag=f'b{w}r{row}';raw=f'hard33.row{row}';ref=f'{tag}.hard'
    if w==31 and row==0:ref='refined31.r0'
    if not Path(ref).exists():
        run(tag+'ref',['./refine','sector.data',str(w),raw,ref,'75','12000',os.getenv('REF_SECONDS','0.52'),'1','30'],['REFINED'],timeout=470)
    refs.append(ref);print(tag,head(ref)[6],'hard',flush=True)
    if w==31 and row==0:
        old=Path('w31r0plane.log')
        if old.exists() and old.read_text().splitlines()[-1:] == ['PLANES_COMPLETE']:continue
        if Path('w31r0pending.log').exists() and Path('w31r0pending.log').read_text().splitlines()[-1:]==['{"status":"EXCLUDED"}']:continue
    caps=[cap if f<row else -1 for f in range(3)]
    pcfg=dict(BAD_INPUT=ref,MONO_BASE='30',PLANE_PHASE='planes',PAIR_CUT='48',PAIR_OUTPUT=tag+'.pending')
    result=run(tag+'plane',['./planes','sector.data',str(w),'tuned31.dat','75',str(row)],['PENDING_PLANES','PLANES_COMPLETE'],pcfg,450)
    if result=='PENDING_PLANES':run(tag+'tail',['./pending','sector.data',str(w),tag+'.pending',str(row),*map(str,caps)],['{"status":"EXCLUDED"}'],timeout=320)
# After the three plane stages all m_r <= cap. If any m_r=cap, its occupied-time count is at most 30.
for row,ref in enumerate(refs):
    caps=[cap-2 if f<row else cap for f in range(3)];tag=f'b{w}r{row}direct'
    run(tag,['./planes','sector.data',str(w),'tuned31.dat','75',str(row)],['DIRECT_DOMAINS_COMPLETE'],
        dict(BAD_INPUT=ref,MONO_BASE='30',PLANE_PHASE='direct',CAPS=','.join(map(str,caps))),timeout=360)
if w==31:
    run('w31zero',['./window','sector.data','31','bank.dat','0','7','3','0','1','3'],['SPARSE_EXCLUDED'],timeout=100)
elif w==32:
    run('w32sparse',['./planes','sector.data','32','bank28.dat','180','0','7','1','2'],['SPARSE_EXCLUDED'],
        dict(BANK_BUDGET='450000'),timeout=650)
else:
    run('w33sparse',['./planes','sector.data','33','bank30.dat','180','0','7','1','4'],['SPARSE_EXCLUDED'],
        dict(BANK_BUDGET='450000'),timeout=1200)
run('b'+str(w)+'mix',['./mixed','sector.data',str(w)],['{"status":"EXCLUDED"}'],timeout=100)
subprocess.run([sys.executable,'record.py','lower',str(w+1)],check=True)
