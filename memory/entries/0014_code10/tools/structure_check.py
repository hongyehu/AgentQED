"""Check the index convention, classes, short cycle counts and pair graphs directly."""
import json
import sys
import numpy as np
from scipy.sparse import csr_matrix, coo_matrix
from scipy.sparse.csgraph import connected_components

def main(path):
    code=json.load(open(path))
    n=code['n'];L=n//160
    for S in ('hx','hz'):
        H=np.asarray(code[S],dtype=np.int32);other=np.asarray(code['hz' if S=='hx' else 'hx'])
        m=len(H);assert H.shape==(48*L,10)
        inc=np.full((3,n),-1,dtype=np.int32)
        for i,row in enumerate(H):
            assert np.all(inc[i//(16*L),row]==-1)
            inc[i//(16*L),row]=i
            lead=H[i//L*L]
            assert np.array_equal(np.sort(row),np.sort(lead//L*L+(lead%L+i%L)%L))
        assert np.all(inc>=0)
        base=inc[:,::L]//L%16
        for half in range(2):
            for j in range(5):
                shift=base[:,80*half+j]
                for g in range(16):
                    assert np.array_equal(base[:,80*half+5*g+j],shift^g)
        for i,j in ((0,1),(1,2),(2,0)):
            x,y=inc[i]%(16*L),16*L+inc[j]%(16*L)
            M=coo_matrix((np.ones(n),(x,y)),shape=(32*L,32*L))
            assert connected_components(M,directed=False,return_labels=False)==1
        B=csr_matrix((np.ones(H.size,np.int32),(np.repeat(np.arange(m),10),H.ravel())),shape=(m,n))
        A=B@B.T;A.setdiag(0);A.eliminate_zeros();assert np.max(A.data)==1
        triangles=(A@A).multiply(A).sum()//6-n;assert triangles==0
        Q=B.T@B;Q.setdiag(0);Q.eliminate_zeros();D=(Q@Q).tocoo()
        ix=(D.row<D.col)&(D.data>=2)
        z=D.data[ix][~Q[D.row[ix],D.col[ix]].A1.astype(bool)]
        n8=int((z*(z-1)//2).sum()//2)
        for row in other:
            assert sum(row<n//2)==5
            for adj in inc:
                a,b=adj[row[row<n//2]],adj[row[row>=n//2]]
                assert len(set(a))==5 and set(a)==set(b)
        print(S,'six-cycles',int(triangles),'eight-cycles',n8,'all structural assertions passed')
if __name__=='__main__':main(sys.argv[1])
