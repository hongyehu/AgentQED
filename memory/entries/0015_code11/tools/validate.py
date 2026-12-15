import subprocess as sp,sys,json
from pathlib import Path
from geometry import *
def run(cmd):return json.loads(sp.check_output(cmd,text=True).splitlines()[-1])
p=sys.argv[1] if len(sys.argv)>1 else 'code.json'
def check(file,S,W,generic=False,expected=None):
    z=run(['bash','certify.sh',file,S,str(W)])
    if generic:assert run(['python','generic.py',file,S,str(W)])['status']==z['status']
    if expected:assert z['status']==expected
    if z['status']=='WITNESS':
        Path('audit_support.json').write_text(json.dumps(z['support']))
        v=run(['kit','verify',file,'--sector',S,'--support','@audit_support.json'])
        assert v['nontrivial_logical'] and v['weight']==z['weight']<=W
    print(file,S,W,z['status'],flush=True)
c=json.load(open(p));h={tuple(sorted(map(transpose,row))) for row in c['hx']}
assert h==set(tuple(sorted(row)) for row in c['hz'])
for S in ['X','Z']:
    cn='control_'+S+'.json'
    pl=run(['kit','control',p,'--sector',S,'--sym','sym.json','-o',cn])
    for f in [p,cn]:
        for w in [3,5]:check(f,S,w,True,'EXCLUDED')
    check(cn,S,pl['planted_weight'],False,'WITNESS')
    check(p,S,json.load(open('answer.json'))['d_upper'],False,'WITNESS')
