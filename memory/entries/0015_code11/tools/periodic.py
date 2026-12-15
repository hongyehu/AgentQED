"""Find a periodic pure-factor witness using the auxiliary information-set sampler."""
import json,os,subprocess,sys,tempfile
from pathlib import Path
from geometry import geometry,factor,pure_support,reduce

def find(path,sector,period,iterations):
    m,A,_,_,basis,norm=geometry(path,sector)
    assert m%period==0
    rows=factor(A,period)
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);src=Path(__file__).resolve().with_name('upper.cpp')
        h=work/'factor'
        h.write_text(f'{9*period} {len(rows)}\n'+''.join(f'{len(r)} '+ ' '.join(map(str,r))+'\n' for r in rows))
        exe=work/'sample'
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp',str(src),'-o',str(exe)],check=True)
        env=dict(os.environ,OMP_NUM_THREADS=os.environ.get('QD_THREADS','48'))
        trials=subprocess.check_output([str(exe),str(h),str(iterations),str(9*period+1)],env=env,text=True)
        for ln in reversed(trials.splitlines()):
            w,*coords=map(int,ln.split());assert w==len(coords)
            for j in range(9):
                supp=pure_support(sum(1<<q for q in coords),period,'U',j)
                if not reduce(sum(1<<q for q in supp),basis):continue
                supp=sorted(map(norm,supp));f=work/'candidate.json';f.write_text(json.dumps(supp))
                v=json.loads(subprocess.check_output(['kit','verify',path,'--sector',sector,'--support','@'+str(f)]))
                assert v['nontrivial_logical'] and v['weight']==len(supp)
                return dict(status='WITNESS',weight=len(supp),support=supp)
    return dict(status='INCONCLUSIVE')
if __name__=='__main__':
    print(json.dumps(find(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))))
