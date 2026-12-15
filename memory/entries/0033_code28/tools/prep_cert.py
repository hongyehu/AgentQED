"""Build exact Tanner incidences and check the torus translations against the input."""
import json
import sys


def torus_shape(n, checks):
    half = n // 2
    if n != 2 * half or len(checks) != half:
        return None
    for width in sorted((w for w in range(1, half+1) if half % w == 0),
                        key=lambda w: max(w, half//w)):
        shape = half // width, width
        if all(sorted(translate(q, *divmod(r, width), shape) for q in checks[0]) == sorted(row)
               for r, row in enumerate(checks)):
            return shape
    return None


def translate(q, di, dj, shape):
    height, width = shape
    block, site = divmod(q, height * width)
    i, j = divmod(site, width)
    return block * height * width + ((i+di) % height) * width + (j+dj) % width


def translations(n, checks, stabilizers):
    shape = torus_shape(n, checks)
    if shape is None:
        return [list(range(n))]
    rows = {tuple(sorted(r)) for r in stabilizers}
    def preserves(p):
        return all(tuple(sorted(p[q] for q in row)) in rows for row in rows)
    def perm(di, dj):
        return [translate(q, di, dj, shape) for q in range(n)]
    # The shape check proves every translated syndrome row belongs to the presentation.
    # Test the supplied stabilizers as well, including in files with rows removed.
    full = preserves(perm(1, 0)) and preserves(perm(0, 1))
    return [p for i in range(shape[0]) for j in range(shape[1])
            if (p := perm(i, j)) and (full or preserves(p))]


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
    moves = translations(n, checks, stabilizers)
    with open(output, 'w') as f:
        print(n,len(checks),len(stabilizers),len(moves),file=f)
        for r in checks + stabilizers + moves:
            print(*r,file=f)


if __name__ == '__main__':
    with open(sys.argv[1]) as f:
        prepare(json.load(f),sys.argv[2],sys.argv[3])
