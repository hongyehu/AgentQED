"""Validate the final search on generated controls, with independent small searches and endpoint checks."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

def run(args, inp=None):
    value=subprocess.run([str(x) for x in args],input=inp,text=True,stdout=subprocess.PIPE,check=True)
    return json.loads(value.stdout.strip().splitlines()[-1])

def witness(code,sec,result,w):
    assert result['status']=='WITNESS' and result['weight']==len(set(result['support']))<=w
    v=run(['kit','verify',code,'--sector',sec,'--support',','.join(map(str,result['support']))])
    assert v['nontrivial_logical']
    return v

def main():
    here=Path(__file__).resolve().parent
    code=Path('code.json').resolve()
    compiler=['g++','-std=c++17','-O3','-march=native','-fopenmp']
    os.environ['OMP_NUM_THREADS']=os.environ.get('QD_THREADS','1')
    report={}
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);sym=tmp/'sym.json'
        run(['kit','sym',code,'-o',sym])
        subprocess.run(compiler+[str(here/'generic.cpp'),'-o',str(tmp/'generic')],check=True)
        subprocess.run(compiler+[str(here/'search.cpp'),'-o',str(tmp/'search')],check=True)
        for sec in ('X','Z'):
            ctrl=tmp/f'control_{sec}.json'
            meta=run(['kit','control',code,'--sector',sec,'--sym',sym,'-o',ctrl])
            for label,path in [('original',code),('control',ctrl)]:
                dat=tmp/'sector.dat';rows=tmp/'sector.txt'
                subprocess.run(['python3',str(here/'prepare.py'),str(path),sec,str(dat)],check=True)
                run(['kit','export',path,'--sector',sec,'-o',rows])
                a=dat.read_text()
                for w in (4,6):
                    generic=run([tmp/'generic',rows,w]);specific=run([tmp/'search',w],a)
                    assert generic['status']==specific['status']=='EXCLUDED'
                    report[f'{sec}_{label}_{w}']=specific
                if label=='control':
                    w=meta['planted_weight'];specific=run([tmp/'search',w],a)
                    report[f'{sec}_plant']=witness(path,sec,specific,w)
                else:
                    w=32;specific=run(['bash',str(here/'certify.sh'),path,sec,w])
                    report[f'{sec}_endpoint']=witness(path,sec,specific,w)
    Path('validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
if __name__=='__main__':main()
