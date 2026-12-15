"""Exhaust the pair-event patterns for cutoffs 24 to 32 on this cyclic family."""
import os,sys,json,subprocess
from pathlib import Path
from flat_geometry import export
from covers import generate
def decision(exe,dat,w,b,t,mode):
    cv=f'cover_{t}_{b}.dat'
    if not Path(cv).exists():generate(t,b,cv)
    cmd=[exe,dat,'flats.dat',str(w),'0','31372',str(b),str(w),cv,str(mode),str(w),'0']
    r=subprocess.run(cmd,stdout=subprocess.PIPE,text=True,check=True)
    v=json.loads(r.stdout.splitlines()[-1]);assert v['status'] in ('EXCLUDED','WITNESS');return v
def main(exe,dat,w):
    w-=w%2;assert 24<=w<=32
    export('flats.dat','hyper.dat')
    k=w//2
    for j,b in [(0,25),(1,24),(2,23)]:
        v=decision(exe,dat,w,b,k-j,10+j)
        if v['status']=='WITNESS':return v
    # At 15 pairs one repeated-coset triple or a monochromatic triple may also be necessary.
    v=decision(exe,dat,w,21 if k>=15 else 22,k-3,7 if k>=15 else 0)
    if v['status']=='WITNESS' or k<16:return v
    # Four exceptions at 16 events have profiles 4, 3+1 or 2+2.
    return decision(exe,dat,w,21,k-4,8)
if __name__=='__main__':print(json.dumps(main(sys.argv[1],sys.argv[2],int(sys.argv[3]))))
