"""Run independent positive and negative checks on the sector search."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from prepare import prepare

def command(args):
    result = subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE)
    return json.loads(result.stdout.strip().splitlines()[-1])

def verify(path, sector, result):
    assert result['status'] == 'WITNESS'
    s = result['support']
    assert len(set(s)) == len(s) == result['weight']
    z = command(['kit','verify',str(path),'--sector',sector,'--support',','.join(map(str,s))])
    assert z['nontrivial_logical'] and z['weight']==len(s)
    return len(s)

def main():
    path = Path(sys.argv[1] if len(sys.argv)>1 else 'code.json')
    os.environ['OMP_NUM_THREADS'] = os.environ.get('QD_THREADS','48')
    with tempfile.TemporaryDirectory(dir='.') as tmp:
        tmp = Path(tmp)
        sy = tmp/'sym.json'
        command(['kit','sym',str(path),'-o',str(sy)])
        c = json.loads(path.read_text())
        ex = json.loads(sy.read_text())['exchange']
        assert sorted(ex) == list(range(c['n']))
        for h,g in [('hx','hz'),('hz','hx')]:
            assert {tuple(sorted(ex[q] for q in row)) for row in c[h]} == {tuple(sorted(row)) for row in c[g]}
        for sector in ['Z','X']:
            control = tmp/('control_'+sector+'.json')
            plant = command(['kit','control',str(path),'--sector',sector,'--sym',str(sy),'-o',str(control)])
            for name in [path,control]:
                for w in [3,5]:
                    a=command(['bash','certify.sh',str(name),sector,str(w)])
                    b=command(['python3','generic.py',str(name),sector,str(w)])
                    assert a['status']==b['status']=='EXCLUDED'
                    print(name.name,sector,w,a['status'],flush=True)
            pw=plant['planted_weight']
            assert verify(control,sector,command(['python3','generic.py',str(control),sector,str(pw)]))<=pw
            for name,w in [(control,pw),(path,26)]:
                warm=command(['bash','certify.sh',str(name),sector,str(w)])
                z=verify(name,sector,warm)
                # Exercise the exhaustive search even when an input-derived positive is available.
                data=tmp/'sector.dat'
                assert prepare(name,sector,w,data,proposals=False) is None
                cold=command(['./slices',str(data),str(w)])
                y=verify(name,sector,cold)
                assert max(y,z)<=w
                print(name.name,sector,'verified warm/core weights',z,y,flush=True)
if __name__=='__main__':
    main()
