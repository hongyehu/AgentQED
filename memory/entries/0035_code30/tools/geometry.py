"""Independent checks on the fibre maps, short cycles, exact covers and Tanner symmetries."""
from algebra import *
import numpy as np
import igraph
from pysat.solvers import Solver
from sympy.combinatorics import Permutation,PermutationGroup
from collections import Counter

def geometry(c):
    n=c['n'];N=n//36
    data={}
    for s in 'XZ':
        R,S,C,T,G=setup(c,s)
        for layer,groups in enumerate(G):
            M=[[0]*N for _ in range(36)]
            for t,g in enumerate(groups):
                assert sorted(q%36 for q in g)==list(range(36))
                for q in g:M[q%36][t]=q//36
            data[s,layer]=M
        H=np.zeros((len(R),n),dtype=np.int64)
        for i,r in enumerate(R):H[i,r]=1
        common=H@H.T;np.fill_diagonal(common,0)
        square=int(np.sum(common*(common-1))//4)
        six=int(np.trace(common@common@common)//6)
        exact=Solver(name='cadical195')
        for col in H.T:
            ids=list(map(int,np.flatnonzero(col)))
            for i,j,k in itertools.combinations(ids,3):six-=int(common[i,j]+common[i,k]+common[j,k]-2)
            exact.add_clause([i+1 for i in ids])
            for i,j in itertools.combinations(ids,2):exact.add_clause([-i-1,-j-1])
        print('syndrome sector',s,'Tanner 4-cycles',square,'6-cycles',six,'exact check cover',exact.solve())
    # The first Z-syndrome layer is Hx and uses the original fibre coordinate.
    assert all(v==list(range(N)) for v in data['Z',0])
    left=[data['X',0][6*a] for a in range(6)]
    right=data['X',1][:6]
    for a,b,t in itertools.product(range(6),range(6),range(N)):
        assert left[a][t]==data['X',0][6*a+b][t]
        assert right[b][t]==data['X',1][6*a+b][t]
        assert left[a][right[b][t]]==right[b][left[a][t]]==data['Z',1][6*a+b][t]
    for side,maps in [('left',left),('right',right)]:
        group=PermutationGroup([Permutation(p) for p in maps])
        print(side,'group order',group.order(),'orbit sizes',list(map(len,group.orbits())),
              'element orders',dict(Counter(int(g.order()) for g in group.generate_schreier_sims())))
    rows=c['hx']+c['hz'];graph=igraph.Graph(n+len(rows),[(q,n+i) for i,r in enumerate(rows) for q in r])
    print('joint Tanner graph automorphism order',graph.count_automorphisms(color=[0]*n+[1]*len(rows)))

if __name__=='__main__':geometry(json.load(open(sys.argv[1])))
