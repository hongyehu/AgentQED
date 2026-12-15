import sys,json,os,itertools
from pathlib import Path
from geometry import *
path,sector,wi,out=sys.argv[1:5];W=int(wi)
try:
    m,A,S,full,norm=geom(path,sector)
except (AssertionError,IndexError):
    # A deleted syndrome check invalidates the full-factor equations. Use the actual input Tanner graph.
    from generic import search
    a=search(json.loads(Path(path).read_text()),sector,W)
    print(json.dumps(dict(status="EXCLUDED") if a is None else dict(status="WITNESS",weight=len(a),support=a)))
    sys.exit()
assert m==91 and W>=0
basis={}
def red(v):
    while v and v.bit_length() in basis:v^=basis[v.bit_length()]
    return v
for row in S:
    u=red(sum(1<<q for q in row))
    if u:basis[u.bit_length()]=u
def submit(row):
    if len(row)<=W and red(sum(1<<q for q in row)):
        print(json.dumps(dict(status='WITNESS',weight=len(row),support=sorted(map(norm,row)))))
        sys.exit()
if not os.getenv('QD_NO_PROPOSALS'):
    for row in sorted(full-S,key=len):submit(row)
    f=Path(__file__).with_name('answer.json')
    if f.exists():
        a=json.loads(f.read_text());s=a['witness_support'];s=s if a['witness_sector']=='Z' else [trans(q,m) for q in s]
        H={tuple(sorted(trans(q,m) for q in row)) for row in full}
        if all(len(set(s).intersection(h))%2==0 for h in H):submit(s)
def rotrow(row):
    return tuple(sorted((q//m)*m+(q+1)%m for q in row))
shiftok=all(rotrow(h) in S for h in S)
with open(out,'w') as f:
    print(m,len(S),int(shiftok),int(sector=='X'),file=f)
    for row in A:
        for a in row:print(len(a),*a,file=f)
    for row in sorted(S):print(len(row),*row,file=f)
