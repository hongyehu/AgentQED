"""Regenerate controls and compare both implementations on positive and negative instances."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from geometry import geom

root = Path(__file__).resolve().parent
path = Path(sys.argv[1]).resolve()
def last(args, **opts):
    out = subprocess.check_output(list(map(str, args)), text=True, **opts)
    return json.loads(out.strip().splitlines()[-1])
def verify(path, sector, ans):
    s = ans['support']
    assert len(s) == ans['weight']
    ans = last(['kit', 'verify', path, '--sector', sector, '--support', ','.join(map(str,s))])
    assert ans['nontrivial_logical']
    return len(s)

with tempfile.TemporaryDirectory() as w:
    sym = Path(w)/'sym.json'
    assert last(['kit','sym',path,'-o',sym])['sector_exchange']
    Z = geom(path,'Z')
    X = geom(path,'X')
    assert Z[1] == X[1] and Z[2] == Z[3] and X[2] == X[3]
    for sector in ['Z','X']:
        control = Path(w)/('control_'+sector+'.json')
        p = last(['kit','control',path,'--sym',sym,'--sector',sector,'-o',control])
        for f in [path,control]:
            for cutoff in [2,3]:
                spec=last(['bash',root/'certify.sh',f,sector,cutoff])
                gen=last([sys.executable,root/'generic.py',f,sector,cutoff])
                assert spec['status'] == gen['status']=='EXCLUDED'
                print(f.name,sector,cutoff,spec['status'],flush=True)
        env=dict(os.environ,QD_NO_PROPOSALS='1')
        pos=last(['bash',root/'certify.sh',control,sector,p['planted_weight']],env=env)
        assert pos['status']=='WITNESS'
        print('core planted',sector,verify(control,sector,pos),flush=True)
        pos=last(['bash',root/'certify.sh',path,sector,25],env=env)
        assert pos['status']=='WITNESS'
        print('original endpoint',sector,verify(path,sector,pos),flush=True)
