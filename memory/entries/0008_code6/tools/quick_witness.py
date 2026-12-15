"""Optional positive presearch. A miss always falls through to exhaustive polygon search."""
import json
from pathlib import Path
import subprocess
import sys

from shorten import make


def run(source, sector, cutoff, work):
    code = json.loads(source.read_text())
    if code['n'] % 10 or code['n'] // 10 > 128:
        return
    sample_sector = sector
    exchange = None
    if sector == 'X' and len(code['hx']) == len(code['hz']):
        sym = work / 'sym.json'
        proc = subprocess.run(['kit','sym',str(source),'-o',str(sym)],capture_output=True)
        if proc.returncode == 0:
            candidate = json.loads(sym.read_text()).get('exchange')
            if candidate and sorted(candidate) == list(range(code['n'])):
                def transforms(a,b):
                    return ({tuple(sorted(candidate[q] for q in row)) for row in code[a]} ==
                            {tuple(sorted(row)) for row in code[b]})
                if transforms('hx','hz') and transforms('hz','hx'):
                    sample_sector, exchange = 'Z', candidate
    data = work / 'shortened.dat'
    make(code, sample_sector, data)
    binary = work / 'sample'
    src = Path(__file__).resolve().with_name('shortsearch.cpp')
    subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp',str(src),'-o',str(binary)],check=True)
    with data.open() as stream:
        subprocess.run([str(binary),'100000','35',str(cutoff)],stdin=stream,cwd=work,check=True)
    candidate = work / 'short_best.json'
    if not candidate.exists():
        return
    support = json.loads(candidate.read_text())
    if exchange:
        support = sorted(exchange[q] for q in support)
    candidate.write_text(json.dumps(support))
    v = json.loads(subprocess.check_output(['kit','verify',str(source),'--sector',sector,'--support','@'+str(candidate)]))
    if v['nontrivial_logical'] and v['weight'] <= cutoff:
        (work / 'hit.json').write_text(json.dumps(dict(status='WITNESS',weight=v['weight'],support=support))+'\n')


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve(), sys.argv[2], int(sys.argv[3]), Path(sys.argv[4]).resolve())
