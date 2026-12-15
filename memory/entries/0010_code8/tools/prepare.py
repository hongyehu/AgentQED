"""Normalize a supplied sector to the 4-column, 3-row cyclic product presentation."""
import json
import sys
from pathlib import Path

def trans(q, m):
    f, t = divmod(q, m)
    if f < 16:
        return m*(4*(f%4)+f//4)+t
    a = f-16
    return m*(16+3*(a%3)+a//3)+t

def word(row):
    return sum(1 << q for q in row)

def remainder(x, piv):
    while x and x.bit_length() in piv:
        x ^= piv[x.bit_length()]
    return x

def prepare(path, sector, bound, out, proposals=True):
    code = json.loads(Path(path).read_text())
    n = code['n']
    assert n % 25 == 0
    m = n//25
    assert m == 35
    flip = lambda q: trans(q, m)
    if sector == 'Z':
        H = [tuple(sorted(r)) for r in code['hx']]
        S = [tuple(sorted(r)) for r in code['hz']]
    else:
        H = [tuple(sorted(map(flip, r))) for r in code['hz']]
        S = [tuple(sorted(map(flip, r))) for r in code['hx']]
    # Restore the product row order by incidence and the monomial in U.
    cells = {}
    for row in H:
        u = [q for q in row if q < 16*m]
        v = [q for q in row if q >= 16*m]
        j, = {q//m%4 for q in u}
        r, = {(q//m-16)//3 for q in v}
        cells.setdefault((r,j), []).append(row)
    ordered = []
    for r in range(3):
        for j in range(4):
            rows = cells[r,j]
            # Use the U diagonal monomial as a common cyclic origin.
            index = lambda row: next(q%m for q in row if q//m == 4*r+j)
            assert all(sum(q//m == 4*r+j for q in row)==1 for row in rows)
            rows = sorted(rows, key=index)
            assert list(map(index, rows)) == list(range(m))
            for t, row in enumerate(rows):
                assert row == tuple(sorted(m*(q//m)+(q+t)%m for q in rows[0]))
            ordered += rows
    pivot = {}
    for row in S:
        x = remainder(word(row), pivot)
        if x: pivot[x.bit_length()] = x
    Hmask = list(map(word, ordered))
    def test(row):
        x = word(row)
        return len(row)<=bound and remainder(x,pivot) and all((x&h).bit_count()%2==0 for h in Hmask)
    # These input-derived proposals give positive results only after both exact tests.
    for row in [tuple(range(f*m,(f+1)*m)) for f in range(25)] + [tuple(map(flip,h)) for h in H]:
        if proposals and test(row):
            ans = sorted(row if sector=='Z' else map(flip,row))
            return dict(status='WITNESS',weight=len(ans),support=ans)
    rot = lambda row: tuple(sorted(m*(q//m)+(q+1)%m for q in row))
    SS=set(S)
    symmetry = all(rot(row) in SS for row in S)
    with open(out, 'w') as f:
        print(m, len(S), int(symmetry), int(sector=='X'),file=f)
        for row in ordered+S:print(len(row),*row,file=f)
    return None

if __name__ == '__main__':
    result=prepare(sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4])
    if result:print(json.dumps(result))
