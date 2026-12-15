"""Cross-check the input, the planted controls, the cutoff endpoint and the saved physical witness."""
import json,sys,time,subprocess
from pathlib import Path

def invoke(*args):
    p=subprocess.run(args,check=True,text=True,stdout=subprocess.PIPE)
    return json.loads(p.stdout.splitlines()[-1])

def verify(path,s,support):
    v=invoke('kit','verify',path,'--sector',s,'--support',','.join(map(str,support)))
    assert v['nontrivial_logical'] and v['weight']==len(support)
    return v

def certify(path,s,w):
    return invoke('bash','certify.sh',path,s,str(w))

if __name__=='__main__':
    path=sys.argv[1] if len(sys.argv)>1 else 'code.json'
    ans=json.loads(Path('answer.json').read_text())
    print('saved witness',verify(path,ans['witness_sector'],ans['witness_support']))
    invoke('kit','sym',path,'-o','sym.json')
    for s in 'XZ':
        control='control_'+s+'.json'
        planted=invoke('kit','control',path,'--sector',s,'--sym','sym.json','-o',control)
        for file in [path,control]:
            for w in [4,5]:
                result=certify(file,s,w)
                reference=invoke(sys.executable,'generic.py',file,s,str(w))
                assert reference['status']==result['status']
                print('small cutoff',file,s,w,result)
        hit=certify(control,s,planted['planted_weight'])
        assert hit['status']=='WITNESS' and hit['weight']<=planted['planted_weight']
        print('planted witness',verify(control,s,hit['support']))
    for s in 'XZ':
        upper_path=Path(f'upper_{s}.json')
        if upper_path.exists():
            saved=json.loads(upper_path.read_text())
            verify(path,s,saved['support'])
            cutoff=saved['weight']
        elif s==ans['witness_sector']:
            cutoff=ans['d_upper']
        else:
            continue
        result=certify(path,s,cutoff)
        assert result['status']=='WITNESS' and result['weight']<=cutoff
        print('endpoint witness',verify(path,s,result['support']),result['support'])
