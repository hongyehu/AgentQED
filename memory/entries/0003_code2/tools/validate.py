"""Run the requested independent checks and retain an auditable report."""
import json
import os
from pathlib import Path
import subprocess
from concurrent.futures import ThreadPoolExecutor

def invoke(args, threads):
    env = dict(os.environ, QD_THREADS=str(threads), OMP_NUM_THREADS=str(threads), OMP_STACKSIZE='32M')
    return subprocess.check_output(args, env=env, text=True)

def final_json(output):
    return json.loads(output.splitlines()[-1])

def verify(code, sector, witness, path):
    path.write_text(json.dumps(witness))
    result = final_json(invoke(['kit', 'verify', code, '--sector', sector, '--support', '@'+str(path)], 1))
    assert result['nontrivial_logical'] and result['weight'] == len(set(witness)) == len(witness)
    return result

def check_case(case):
    code, sector, planted = case
    stem = Path(code).stem+'-'+sector
    input_path = stem+'.txt'
    invoke(['kit', 'export', code, '--sector', sector, '-o', input_path], 1)
    logs = []
    for cutoff in (6,8):
        args = ['bash', 'certify.sh', code, sector, str(cutoff)]
        spec = final_json(invoke(args, 9))
        generic = final_json(invoke(['./generic',input_path,str(cutoff)], 9))
        expected = 'WITNESS' if planted and cutoff == 8 else 'EXCLUDED'
        assert spec['status'] == generic['status'] == expected
        checks = []
        if expected == 'WITNESS':
            for search,verdict in [('specialised',spec),('generic',generic)]:
                assert verdict['weight'] == len(verdict['support']) == 8
                # The certifier checks its own witness with kit before returning.
                if search == 'generic':
                    checks.append(verify(code,sector,verdict['support'],Path(stem+'-generic-support.json')))
        logs.append(dict(code=code,sector=sector,cutoff=cutoff,specialised=spec,generic=generic,checks=checks))
    return logs

def witness_case():
    answer=json.loads(Path('answer.json').read_text())
    sector=answer['witness_sector']
    checked=verify('code.json',sector,answer['witness_support'],Path('final-support.json'))
    output=invoke(['bash','certify.sh','code.json',sector,str(answer['d_upper'])],8)
    verdict=final_json(output)
    assert verdict['status']=='WITNESS' and verdict['weight']==answer['d_upper']
    return dict(saved_support=checked, at_upper=verdict)

if __name__ == '__main__':
    cases=[(code,s,code!='code.json') for s in 'XZ' for code in ('code.json','control_'+s+'.json')]
    with ThreadPoolExecutor(max_workers=5) as pool:
        cases_done=[pool.submit(check_case,case) for case in cases]
        sanity=pool.submit(witness_case)
        report=dict(small=[x for f in cases_done for x in f.result()], sanity=sanity.result())
    Path('validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
