"""Regenerate planted controls, compare the independent solver, and replay known endpoints."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main(code_file, answer_file):
    here = Path(__file__).resolve().parent
    code_file = Path(code_file).resolve()
    answer = json.loads(Path(answer_file).read_text())
    env = dict(os.environ, OMP_NUM_THREADS=os.environ.get('QD_THREADS', '48'))
    env.pop('POLYGON_CANDIDATE', None)
    log = {}

    def command(*args, stdin=None, environment=env):
        output = subprocess.run(list(map(str,args)), stdin=stdin, capture_output=True, text=True,
                                env=environment, check=True)
        return output.stdout, output.stderr

    def result(*args, stdin=None, environment=env):
        out, err = command(*args, stdin=stdin, environment=environment)
        return json.loads(out.strip().splitlines()[-1]), err.strip()

    def verify(path, sector, support):
        check, _ = result('kit','verify',path,'--sector',sector,'--support',','.join(map(str,support)))
        assert check['nontrivial_logical'] and check['weight'] == len(support)
        return check

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        binary, generic = tmp/'polygon', tmp/'generic'
        for source, target in [('fast.cpp', binary), ('generic.cpp', generic)]:
            command('g++','-O3','-std=c++17','-march=native','-fopenmp','-pthread',here/source,'-o',target)
        result('kit','sym',code_file,'-o',tmp/'sym.json')
        for sector in 'XZ':
            control = tmp/f'control{sector}.json'
            plant, _ = result('kit','control',code_file,'--sector',sector,'--sym',tmp/'sym.json','-o',control)
            for tag, path in [('full',code_file), ('control',control)]:
                data = tmp/f'{tag}{sector}.dat'
                flat = tmp/f'{tag}{sector}.txt'
                command(sys.executable,here/'prepare.py',path,sector,data)
                result('kit','export',path,'--sector',sector,'-o',flat)
                for w in (4,6):
                    with data.open() as f:
                        a, sa = result(binary,w,stdin=f)
                    b, sb = result(generic,flat,w)
                    assert a['status'] == b['status']
                    if a['status'] == 'WITNESS':
                        verify(path,sector,a['support'])
                        verify(path,sector,b['support'])
                    log[f'{sector}_{tag}_{w}'] = dict(polygon=a, generic=b, run=[sa,sb])
                if tag == 'control':
                    w = plant['planted_weight']
                    with data.open() as f:
                        a, sa = result(binary,w,stdin=f)
                    assert a['status'] == 'WITNESS' and a['weight'] <= w
                    log[f'{sector}_planted'] = dict(result=a, verification=verify(path,sector,a['support']),run=sa)
            candidates = {}
            if sector == answer['witness_sector']:
                candidates['answer'] = answer['witness_support']
            literature = code_file.parent/'published.json'
            if literature.exists():
                op = json.loads(literature.read_text()).get('operators',{}).get(sector)
                if op:
                    candidates['supplied'] = op
            for name,support in candidates.items():
                initial = verify(code_file,sector,support)
                seed = tmp/'preferred';seed.write_text(' '.join(map(str,support)))
                with (tmp/f'full{sector}.dat').open() as f:
                    a, sa = result(binary,len(support),stdin=f,environment=dict(env,POLYGON_CANDIDATE=str(seed)))
                assert a['status'] == 'WITNESS' and a['weight'] <= len(support)
                log[f'{sector}_{name}'] = dict(input_check=initial, result=a, verification=verify(code_file,sector,a['support']),run=sa)
    print(json.dumps(log,indent=2))


if __name__ == '__main__':
    main(*sys.argv[1:])
