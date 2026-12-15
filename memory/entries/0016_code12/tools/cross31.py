from pathlib import Path
import subprocess,os,struct,json,sys,time
def run(tag,args,accepted,cfg=None,lim=125):
    p=Path(tag+'.log')
    if p.exists() and p.read_text().splitlines()[-1:] and p.read_text().splitlines()[-1] in accepted:return p.read_text().splitlines()[-1]
    env={**os.environ,'OMP_NUM_THREADS':'48','TRACK_UPPER':str(json.load(open('answer.json'))['d_upper']),**(cfg or {})}
    with p.open('w') as f:subprocess.run(args,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=lim,check=True)
    s=p.read_text().splitlines();print(tag,s[-2:],flush=True);assert s[-1] in accepted;return s[-1]
def n(path):return struct.unpack('i',Path(path).read_bytes()[:4])[0]
def solve(tag,path,row,caps,cfg={}):
    if n(path)==0:return
    xs=list(map(str,caps));out=tag+'.rest'
    x=run(tag+'pre',['./tail_filter','sector.data','31',path,out,str(row),*xs,'129','0.34'],['PENDING','EXCLUDED_DOMAINS'],{**cfg,'PREFER_TIME':'1','SOFT_WIDE':'1'},90)
    if x=='PENDING':run(tag+'end',['./pending','sector.data','31',out,str(row),*xs],['{"status":"EXCLUDED"}'],{**cfg,'PREFER_TIME':'1','WIDE_GROUPS':'1'},95)
def cross(tag,path,hard,caps,cfg):
    if n(path)==0:return
    out=tag+'.dom';x=run(tag,['./cross_domains','sector.data','31',path,hard,out,*map(str,caps),'44'],['CROSS_COMPLETE','PENDING'],cfg,170)
    if x=='PENDING':solve(tag+'tail',out,int(tag[-1]),caps,cfg)
part=sys.argv[1]
if part=='root':
    path='last31root.bin';cfg=dict(EXACT_FIBRE='0',FIBRE_MIN='2')
    cross('c31root1',path,'smaller31r1.hard',[2,-1,-1],cfg)
    cross('c31root2',path,'b31r2.hard',[2,0,-1],cfg)
    solve('c31rootzero',path,0,[2,0,0],cfg)
elif part=='r1':
    path='last31r1.bin';h='c31alternate.hard'
    if n(path):
        run('c31alternate',['./planes','sector.data','31','tuned31.dat','88','2'],['BANK_COMPLETE'],dict(CAPS='0,-1,-1',BAD_OUTPUT=h,PLANE_PHASE='bank',BANK_BUDGET='350000'),100)
        cross('c31next2',path,h,[0,-1,-1],{})
        solve('c31nextzero',path,1,[0,-1,0])
else:raise ValueError(part)
Path('c31'+part+'.complete').write_text('covered all remaining domains\n')
if Path('factor.support').exists():subprocess.run([sys.executable,'record.py','upper','factor.support'],check=True)
