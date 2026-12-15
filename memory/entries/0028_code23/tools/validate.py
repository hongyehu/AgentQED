"""Cross-check small cutoffs, regenerate both planted controls and verify all positive results."""
import json, subprocess, sys
from pathlib import Path
def run(args):
    out=subprocess.check_output(args,text=True)
    return json.loads(out.strip().splitlines()[-1])
def verify(path,side,support):
    r=run(['kit','verify',path,'--sector',side,'--support',','.join(map(str,support))])
    assert r['nontrivial_logical'] and r['weight']==len(support)
    return r
if __name__=='__main__':
    path=sys.argv[1]
    tmp=run(['kit','sym',path,'-o','sym.json'])
    for side in ('X','Z'):
        control='control_'+side+'.json'
        seed=run(['kit','control',path,'--sector',side,'--sym','sym.json','-o',control])
        for f in (path,control):
            for w in (3,5):
                g=run([sys.executable,'generic.py',f,side,str(w)])
                s=run(['bash','certify.sh',f,side,str(w)])
                assert g['status']==s['status']
                print(f,side,w,s['status'],flush=True)
        s=run(['bash','certify.sh',control,side,str(seed['planted_weight'])])
        assert s['weight']<=seed['planted_weight']
        print(control,side,verify(control,side,s['support']),flush=True)
    answer_path=Path('answer.json')
    a=json.loads(answer_path.read_text()) if answer_path.exists() else None
    if len(sys.argv)>2:
        endpoints=[(side,int(sys.argv[2])) for side in ('X','Z')]
    elif a:
        endpoints=[(a['witness_sector'],a['d_upper'])]
    else:
        endpoints=[]
    for side,w in endpoints:
        s=run(['bash','certify.sh',path,side,str(w)])
        assert s['status']=='WITNESS' and s['weight']<=w
        print('endpoint',side,s,verify(path,side,s['support']),flush=True)
    if a:
        print('answer',verify(path,a['witness_sector'],a['witness_support']),flush=True)
