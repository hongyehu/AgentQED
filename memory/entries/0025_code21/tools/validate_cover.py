"""Positive checks of each erasure pattern against a row-deletion control."""
import json,subprocess,sys,os,tempfile
from pathlib import Path
from audit_result import test
def main():
    flats=Path('flats.dat').read_text().splitlines()
    for s in 'XZ':
        c=json.load(open(f'control_{s}.json'));word=set(json.load(open(f'positive_{s}.json'))['support'])
        h=c['hz' if s=='X' else 'hx'];times=[r for r in range(89) for j in range(len(word.intersection(h[r]))//2)]
        patterns={10:[0,0,0],11:[0,0,1],12:[0,0,2],13:[0,0,3],0:[1,1,1],2:[0,1,2]}
        todo=dict(patterns)
        for i,flat in enumerate(flats):
            if not todo:break
            for off in range(89):
                bins=[0]*4
                for r in times:bins[int(flat[(r+off)%89])]+=1
                for d in range(4):
                    pat=sorted(bins[:d]+bins[d+1:])
                    for mode,v in list(todo.items()):
                        if v!=pat:continue
                        index=4*i+d;exe='./fused' if mode==2 else './lowcoset';mode2=6 if mode==2 else mode
                        cmd=[exe,f'ct_{s}.dat','flats.dat','12',str(index),str(index+1),'22','12','cover12_22.dat',str(mode2),'12']
                        p=subprocess.run(cmd,capture_output=True,text=True,check=True,env=dict(os.environ,OMP_NUM_THREADS='1'))
                        y=json.loads(p.stdout.splitlines()[-1]);assert y['status']=='WITNESS' and y['weight']==12,(s,mode,p.stdout)
                        test(c,s,y['support'])
                        verified=json.loads(subprocess.check_output(['kit','verify',f'control_{s}.json','--sector',s,'--support',','.join(map(str,y['support']))]))
                        assert verified['nontrivial_logical'];print(s,mode,index,verified['weight']);del todo[mode]
                if not todo:break
        assert not todo
if __name__=='__main__':main()
