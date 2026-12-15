"""Read the actual matrices. Put the syndrome rows in cyclic product order."""
import json
import sys
from pathlib import Path

def trans(q,m):
    f,t=divmod(q,m)
    if f<25:return m*(5*(f%5)+f//5)+t
    f-=25
    return m*(25+4*(f%4)+f//4)+t

def prepare(path,sector,cutoff,out,proposals=True):
    c=json.loads(Path(path).read_text());m=c['n']//41
    assert sector in ('X','Z') and m==21 and 41*m==c['n'] and cutoff>=0
    H,S=(c['hx'],c['hz']) if sector=='Z' else (c['hz'],c['hx'])
    normalize=lambda q: q if sector=='Z' else trans(q,m)
    H=[tuple(sorted(map(normalize,row))) for row in H]
    S=[tuple(sorted(map(normalize,row))) for row in S]
    cells={}
    for row in H:
        u=[q for q in row if q<25*m];v=[q for q in row if q>=25*m]
        j,={q//m%5 for q in u};r,={(q//m-25)//4 for q in v}
        assert sorted(q//(5*m) for q in u)==list(range(5))
        assert sorted((q//m-25)%4 for q in v)==list(range(4))
        cells.setdefault((r,j),[]).append(row)
    ordered=[]
    for r in range(4):
        for j in range(5):
            rows=sorted(cells[r,j],key=lambda h:h[0]%m)
            assert len(rows)==m
            for t,row in enumerate(rows):
                assert row==tuple(m*(q//m)+(q+t)%m for q in rows[0])
            ordered+=rows
    assert len(H)==len(ordered)
    mask=lambda h:sum(1<<q for q in h)
    if proposals:
        piv={}
        def red(x):
            while x and x.bit_length() in piv:x^=piv[x.bit_length()]
            return x
        for row in S:
            b=red(mask(row))
            if b:piv[b.bit_length()]=b
        hmask=list(map(mask,H))
        for h in H:
            row=tuple(trans(q,m) for q in h);b=mask(row)
            if len(row)<=cutoff and red(b) and all(not((b&k).bit_count()&1) for k in hmask):
                return dict(status='WITNESS',weight=len(row),support=sorted(map(normalize,row)))
    rot=lambda row:tuple(m*(q//m)+(q+1)%m for q in row)
    ss=set(S)
    with open(out,'w') as f:
        print(m,len(S),int(all(rot(h) in ss for h in S)),int(sector=='X'),file=f)
        for row in ordered+S:print(len(row),*row,file=f)
    return None

if __name__=='__main__':
    result=prepare(sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4])
    if result:print(json.dumps(result))
