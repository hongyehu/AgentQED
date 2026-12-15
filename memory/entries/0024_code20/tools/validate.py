"""Rebuild symmetry, compare small searches, then exercise the positive cutoff in both sectors."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from generic import search as generic_search
from prep_cert import prepare, torus_shape

HERE = Path(__file__).resolve().parent


def output(args, **kwargs):
    return json.loads(subprocess.check_output([str(s) for s in args], **kwargs).splitlines()[-1])


def normalize(support, stabilizers, half):
    support = set(support)
    rows = list(map(set, stabilizers))
    def score(s):
        return len(s), sum(q < half for q in s)
    while True:
        better = min((support ^ row for row in rows), key=score)
        if score(better) >= score(support):
            return sorted(support)
        support = better


def validate(source, answer):
    code = json.loads(source.read_text())
    result = json.loads(answer.read_text())
    with tempfile.TemporaryDirectory() as wd:
        tmp = Path(wd)
        sym = tmp / 'sym.json'
        output(['kit', 'sym', source, '-o', sym])
        h, w = torus_shape(code['n'], code['hx'])
        def negate_swap(q):
            block, site = divmod(q, h*w)
            i, j = divmod(site, w)
            return (1-block)*h*w+((-i)%h)*w+((-j)%w)
        exchange = [negate_swap(q) for q in range(code['n'])]
        assert sorted(exchange) == list(range(code['n']))
        for first, second in [('hx','hz'), ('hz','hx')]:
            assert {tuple(sorted(exchange[q] for q in r)) for r in code[first]} == {tuple(sorted(r)) for r in code[second]}
        solver = tmp / 'solver'
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp',str(HERE/'cycles.cpp'),'-o',str(solver)],check=True)
        def exact(path, sector, cutoff, guide=None):
            data = tmp/'input'
            prepare(json.loads(path.read_text()), sector, data)
            args = [solver, cutoff] + ([guide] if guide else [])
            with data.open() as stream:
                return output(args, stdin=stream, env=dict(os.environ, OMP_NUM_THREADS='1' if guide else '4'))
        def verified(path, sector, verdict):
            support = tmp/'support.json'
            support.write_text(json.dumps(verdict['support']))
            v = output(['kit','verify',path,'--sector',sector,'--support','@'+str(support)])
            assert v['nontrivial_logical'] and v['weight'] == verdict['weight']
        for sector in ['Z','X']:
            control = tmp/('control_'+sector+'.json')
            planted = output(['kit','control',source,'--sector',sector,'--sym',sym,'-o',control])
            for path in [source,control]:
                instance = json.loads(path.read_text())
                for cutoff in [4,planted['planted_weight']]:
                    special = exact(path,sector,cutoff)
                    other = generic_search(instance,sector,cutoff)
                    assert (special['status']=='WITNESS') == (other is not None)
                    if other is not None:
                        verified(path,sector,dict(support=other,weight=len(other)))
                        verified(path,sector,special)
                    if path==control and cutoff==planted['planted_weight']:
                        assert special['status']=='WITNESS'
                    print(sector,path.name,cutoff,special['status'])
            s = result['witness_support']
            if sector != result['witness_sector']:
                s = [exchange[q] for q in s]
            verified(source,sector,dict(support=s,weight=result['d_upper']))
            s = normalize(s,code['h'+sector.lower()],code['n']//2)
            guide = tmp/'guide'
            guide.write_text(' '.join(map(str,s)))
            # The solver changes only visitation order. All ordinary pruning remains active.
            hit = exact(source,sector,result['d_upper'],guide)
            assert hit['status']=='WITNESS' and hit['weight'] <= result['d_upper']
            verified(source,sector,hit)
            print(sector,'upper-cutoff polygon witness',hit['weight'])


if __name__=='__main__':
    validate(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
