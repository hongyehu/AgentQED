"""Exhaust weight at most 31 using occupied-time counts and the sparse monomial equality cases."""
import json,os,struct,subprocess,sys
from pathlib import Path
base=Path(__file__).resolve().parent
data,tmp=map(Path,sys.argv[1:3]);bank=tmp/'bank31'
subprocess.run([sys.executable,base/'maskgen.py',bank,'4','7','1','2','0'],check=True)
def run(name,args,config=None):
    res=subprocess.run([str(base/name),*map(str,args)],env={**os.environ,**(config or {})},stdout=subprocess.PIPE,text=True,check=True)
    line=res.stdout.strip().splitlines()[-1]
    if line.startswith('{') and json.loads(line)['status']=='WITNESS':
        print(line);sys.exit(0)
    return line
def doms(src,out):
    s=src.read_bytes();n=struct.unpack('7i',s[:28])[-1];assert len(s)==28+128*n
    out.write_bytes(struct.pack('i',n)+b''.join(s[44+128*j:156+128*j] for j in range(n)))
def finish(src,out,row,caps,config=None,filter_only=False):
    cfg={} if config is None else config
    s=run('tail_filter',[data,31,src,out,row,*caps,140,0.35],cfg)
    assert s in ('PENDING','EXCLUDED_DOMAINS')
    if s=='EXCLUDED_DOMAINS':return False
    if filter_only:return True
    line=run('pending',[data,31,out,row,*caps],{**cfg,'PREFER_TIME':'1','WIDE_GROUPS':'1'})
    assert json.loads(line)['status']=='EXCLUDED'
    return False
def secondary(tag,row,caps,base_count=None):
    first=tmp/(tag+'.first');dest=tmp/(tag+'.hard')
    opts=dict(BAD_OUTPUT=str(first),PLANE_PHASE='bank',BANK_BUDGET='650000',CAPS=','.join(map(str,caps)))
    assert run('planes',[data,31,bank,85,row],opts)=='BANK_COMPLETE'
    if base_count is None:return first
    assert run('refine',[data,31,first,dest,126,8000,.22,1,base_count],dict(SOFT_WIDE='1',PREFER_TIME='1'))=='REFINED'
    return dest
def cross(tag,src,bank_path,row,caps,config):
    out=tmp/(tag+'.domains');res=run('vcross',[data,31,src,bank_path,out,*caps,44],config)
    assert res in ('CROSS_COMPLETE','PENDING')
    if res=='PENDING':finish(out,tmp/(tag+'.tail'),row,caps,config)
for r in range(3):
    initial=tmp/f'r{r}initial';hard=tmp/f'r{r}hard';inputs=tmp/f'r{r}dom'
    assert run('planes',[data,31,bank,76,r],dict(BAD_OUTPUT=str(initial),PLANE_PHASE='bank',BANK_BUDGET='800000',SOFT_FUEL='250'))=='BANK_COMPLETE'
    if r==0:
        assert run('refine',[data,31,initial,hard,73,9000,.36])=='REFINED'
        pend=tmp/'plane';tail=tmp/'remaining'
        line=run('planes',[data,31,bank,73,0],dict(BAD_INPUT=str(hard),PLANE_PHASE='planes',PAIR_CUT='54',PAIR_OUTPUT=str(pend),LOW_ENGINE='1'))
        assert line in ('PLANES_COMPLETE','PENDING_PLANES')
        if line=='PENDING_PLANES' and finish(pend,tail,0,[-1]*3,filter_only=True):
            # With <=28 occupied times, a third independent vanishing selector extends the hard plane.
            third=tmp/'third'
            line=run('flats3',[data,31,bank,hard,tail,third,43]);assert line in ('THREE_FLATS_COMPLETE','PENDING_EXTENSIONS')
            if line=='PENDING_EXTENSIONS':finish(third,tmp/'thirdrest',0,[-1]*3)
            # At 29 occupied times, a word with >=4 monomial symbols has exactly four.
            finish(tail,tmp/'four',0,[4,-1,-1],dict(EXACT_FIBRE='0',FIBRE_MIN='4'))
        doms(hard,inputs)
        # Two monomial symbols imply <=30 occupied times, so a single nonzero selector suffices.
        cfg=dict(EXACT_FIBRE='0',FIBRE_MIN='2');remaining=tmp/'two'
        if finish(inputs,remaining,0,[2,-1,-1],cfg,filter_only=True):
            # With m0=2, split by the first remaining positive monomial fibre. It admits a selector.
            b1=secondary('second1',1,[2,-1,-1],30);cross('z1',remaining,b1,1,[2,-1,-1],cfg)
            b2=secondary('second2',2,[2,0,-1],30);cross('z2',remaining,b2,2,[2,0,-1],cfg)
            finish(remaining,tmp/'zlast',0,[2,0,0],cfg)
    else:
        # Previous monomial fibres are zero. Any positive even weight on this fibre admits a single selector.
        doms(initial,inputs)
        if r==1:
            remaining=tmp/'direct1'
            if finish(inputs,remaining,1,[0,-1,-1],filter_only=True):
                other=secondary('secondfree',2,[0,-1,-1]);cross('alt2',remaining,other,2,[0,-1,-1],{})
                finish(remaining,tmp/'altzero',1,[0,-1,0])
        else:finish(inputs,tmp/'direct2',2,[0,0,-1])
subprocess.run([sys.executable,base/'maskgen.py',tmp/'small','3','4'],check=True)
assert run('window',[data,31,tmp/'small',0,7,3,0,1,3])=='SPARSE_EXCLUDED'
print('{"status":"EXCLUDED"}')
