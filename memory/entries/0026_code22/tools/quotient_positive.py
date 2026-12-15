"""Rebuild cyclic quotient candidates, then check their exact physical syndrome."""
import json,os,sys,subprocess,contextlib,io
from pathlib import Path
from gauge import load
from qpool import run
def find(path,side,W,work):
    path=Path(path).resolve()
    c=json.loads(path.read_text())
    if c['n']!=28800 or len(c['hx'])!=len(c['hz']):return
    try:m,L,g,A,B=load(c)
    except (ValueError,KeyError,IndexError,AssertionError):return
    if m!=15 or L!=64:return
    src=Path(__file__).resolve().parent
    os.chdir(work)
    os.symlink(path,'code.json')
    checks,stabs=(c['hx'],c['hz']) if side=='Z' else (c['hz'],c['hx'])
    if any(len(r)!=6 for r in checks+stabs):return
    with open('label.in','w')as f:
        print(c['n'],len(checks),len(stabs),0,file=f)
        for row in checks+stabs:print(*row,file=f)
    for source,exe in [('tags.cpp','tags'),('qcomplement.cpp','complement')]:
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp',str(src/source),'-o',exe],check=True)
    with open('label.in') as f,open('labels'+side+'.bin','wb')as fo:
        subprocess.run(['./tags'],stdin=f,stdout=fo,check=True)
    with open('offsets.map','w') as f:
        print(*(g[(m+i,m+j) if h==0 else (i,j)]%64 for h in range(2) for i in range(m) for j in range(m)),file=f)
    for p in ((2,1) if side=='Z' else (1,2)):
        with contextlib.redirect_stdout(io.StringIO()):run(side,p,32)
        candidates=json.load(open(f'real{side}quot{p}.32.json'))
        for a in sorted(candidates,key=len):
            s=set(a)
            # Native labels annihilate every input stabilizer. A nonzero label is a row-space obstruction.
            if len(a)<=W and len(a)==len(s) and all(sum(q in s for q in r)%2==0 for r in checks):
                return a
if __name__=='__main__':
    a=find(sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4])
    if a:print(json.dumps(dict(status='WITNESS',weight=len(a),support=a)))
