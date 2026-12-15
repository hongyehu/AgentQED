"""Rebuild the two controls and check the public certifier, small generic search and witnesses."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

def result(*args):
    raw = subprocess.check_output([str(x) for x in args],text=True)
    return json.loads(raw.strip().splitlines()[-1])

def verify(code, sector, support):
    v = result('kit','verify',code,'--sector',sector,'--support',','.join(map(str,support)))
    assert v['nontrivial_logical'] and v['weight']==len(support)
    return v['weight']

def certify(code, sector, cutoff):
    return result('bash',ROOT/'certify.sh',code,sector,cutoff)

def generic(code, sector, cutoff):
    return result(sys.executable,ROOT/'generic.py',code,sector,cutoff)

def main(code_path, answer_path):
    code=json.loads(Path(code_path).read_text())
    ans=json.loads(Path(answer_path).read_text())
    m=code['n']//2
    def exchange(q):
        return m*(1-q//m)+(-q)%m
    for a,b in [('hx','hz'),('hz','hx')]:
        assert {tuple(sorted(exchange(q) for q in row)) for row in code[a]} == {tuple(sorted(row)) for row in code[b]}
    assert verify(code_path,ans['witness_sector'],ans['witness_support'])==ans['d_upper']
    support=[exchange(q) for q in ans['witness_support']]
    assert verify(code_path,('X' if ans['witness_sector']=='Z' else 'Z'),support)==ans['d_upper']
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        result('kit','sym',code_path,'-o',tmp/'sym.json')
        for sector in ('X','Z'):
            ctrl=tmp/f'control_{sector}.json'
            planted=result('kit','control',code_path,'--sector',sector,'--sym',tmp/'sym.json','-o',ctrl)
            w=planted['planted_weight']
            for file in (code_path,ctrl):
                for cutoff in (6,w):
                    a=certify(file,sector,cutoff)
                    b=generic(file,sector,cutoff)
                    assert a['status']==b['status']
                    if file==ctrl and cutoff==w:
                        assert a['status']=='WITNESS'
                    for v in (a,b):
                        if v['status']=='WITNESS':
                            assert verify(file,sector,v['support'])==v['weight']<=cutoff
            assert certify(code_path,sector,ans['d_lower']-1)['status']=='EXCLUDED'
            end=certify(code_path,sector,ans['d_upper'])
            assert end['status']=='WITNESS' and verify(code_path,sector,end['support'])==ans['d_upper']
            print(f'{sector} controls, direct generic comparisons, cutoff exclusions and endpoint witness passed.',flush=True)
    print('Verified both sector exchanges and the recorded logical.')

if __name__=='__main__':
    main(sys.argv[1],sys.argv[2])
