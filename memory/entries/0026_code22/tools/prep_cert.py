"""Build exact Tanner incidences and check the torus translations against the input."""
import json
import sys


def translations(n, checks, stabilizers):
    L=64
    assert n%L==0
    shift=lambda q,s: q//L*L+(q+s)%L
    sets=[{tuple(sorted(r)) for r in rows} for rows in (checks,stabilizers)]
    def valid(s):
        return all(all(tuple(sorted(shift(q,s) for q in row)) in rows for row in rows) for rows in sets)
    step=1
    while step<L and not valid(step):step*=2
    return [[shift(q,s) for q in range(n)] for s in range(0,L,step)]

def prepare(code, sector, output):
    if sector not in ('X','Z'):
        raise ValueError('expected X or Z')
    checks, stabilizers = (code['hx'],code['hz']) if sector=='Z' else (code['hz'],code['hx'])
    n = code['n']
    if not all(len(r) == len(set(r)) == 6 and all(0 <= q < n for q in r)
               for r in checks + stabilizers):
        raise ValueError('expected weight-six generator rows')
    columns = [[] for _ in range(n)]
    for i, r in enumerate(checks):
        for q in r:
            columns[q].append(i)
    if not all(len(c) == 3 for c in columns):
        raise ValueError('expected syndrome column degree three')
    if not all(len({q for i in c for q in checks[i]}) == 16 for c in columns):
        raise ValueError('syndrome rows must be free of Tanner squares')
    stab_columns = [[] for _ in range(n)]
    for index, row in enumerate(stabilizers):
        for q in row:
            stab_columns[q].append(index)
    for q, incident in enumerate(stab_columns):
        # Pair and chain updates use the unique overlap of two intersecting generators.
        if len(incident) > 3 or len({v for i in incident for v in stabilizers[i]} - {q}) != 5 * len(incident):
            raise ValueError('expected square-free stabilizer incidences of degree at most three')
    moves = translations(n, checks, stabilizers)
    with open(output, 'w') as f:
        print(n,len(checks),len(stabilizers),len(moves),file=f)
        for r in checks + stabilizers + moves:
            print(*r,file=f)


if __name__ == '__main__':
    with open(sys.argv[1]) as f:
        prepare(json.load(f),sys.argv[2],sys.argv[3])
