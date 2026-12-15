"""Bounded SAT subproblems for the equality case: four monomial symbols and 29 occupied vertices at weight 31."""
import json,sys,struct,os,time
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations,product
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from geometry import geom
m,A,*_=geom(sys.argv[1],'Z');assert m==91
data=Path(sys.argv[2]).read_bytes();count=struct.unpack('i',data[:4])[0];dest=sys.argv[3];budget=int(sys.argv[4]);row=int(sys.argv[5]) if len(sys.argv)>5 else 0
def work(ix):
    s=data[4+112*ix:4+112*(ix+1)];w=[int.from_bytes(s[16*f:16*f+16],'little') for f in range(7)]
    pool=IDPool();checks=[[[] for _ in range(m)] for _ in range(3)];codes=[];mono=[]
    for f in range(7):
        for t in range(m):
            if not w[f]>>t&1:continue
            var=pool.id((f,t));codes.append(var)
            if f==row:mono.append(var)
            for r in range(3):
                for a in A[r][f]:checks[r][(t-a)%m].append(var)
    if len(mono)<4 or len(codes)<31:return ix,False,[]
    cnf=[]
    for r in range(3):
        for cs in checks[r]:
            if not cs:continue
            if r==row:
                # At weight 31 and monomial weight four there are 58 incidences.
                # Exactly 29 occupied times forces degree two at every occupied time.
                for a,b,c in combinations(cs,3):cnf.append([-a,-b,-c])
                for a in cs:cnf.append([-a]+[b for b in cs if b!=a])
            elif len(cs)<=4:
                for bits in product((0,1),repeat=len(cs)):
                    if sum(bits)%2:cnf.append([-v if bit else v for v,bit in zip(cs,bits)])
            else:
                x=cs[0]
                for y in cs[1:-1]:
                    z=pool.id();cnf.extend([[-x,-y,-z],[-x,y,z],[x,-y,z],[x,y,-z]]);x=z
                cnf.extend([[-x,cs[-1]],[x,-cs[-1]]])
    cnf.extend(CardEnc.equals(mono,4,vpool=pool,encoding=EncType.seqcounter).clauses)
    cnf.extend(CardEnc.equals(codes,31,vpool=pool,encoding=EncType.totalizer).clauses)
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(budget);v=sol.solve_limited(expect_interrupt=True)
        if v:
            model=set(sol.get_model());out=[7*m*f+t for f,t in (pool.obj(v) for v in codes if v in model)]
            return ix,True,out
        return ix,v,[]
if __name__=='__main__':
    st=time.monotonic();left=[];ends=0
    with ProcessPoolExecutor(max_workers=min(48,int(os.getenv('QD_THREADS','48')))) as e:
        for i,res,word in e.map(work,range(count),chunksize=1):
            if res is None:left.append(i)
            elif res:Path('sat.support').write_text(json.dumps(word));print('WITNESS',word,flush=True);raise SystemExit(0)
            else:ends+=1
    Path(dest).write_bytes(struct.pack('i',len(left))+b''.join(data[4+112*i:4+112*(i+1)] for i in left))
    print('SAT domains',count,'excluded',ends,'remaining',len(left),'seconds',time.monotonic()-st)
    print('PARTIAL' if left else 'SAT_EXCLUDED')
