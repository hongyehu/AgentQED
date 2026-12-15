"""Recover an integral lift from all commutation pairings and build local periodic patches."""
import itertools,json,sys,math
import numpy as np,sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
def geometry(c,sec):
    m=len(c['hx'])//4;F=c['n']//m
    def mat(k):return np.array(c[k][::m])%m
    a,b=(mat('hx'),mat('hz')) if sec=='Z' else (mat('hz'),mat('hx'))
    A=(a-a[0])%m;B=(b-a[0])%m;A=(A-A[:,:1])%m;B=(B-B[:,:1])%m;eq=[]
    for i,j in itertools.product(range(4),repeat=2):
        for f,g in itertools.combinations(range(F),2):
            if (A[i,f]-A[i,g]-B[j,f]+B[j,g])%m:continue
            q=[0]*(7*(F-1))
            for h,k in [(f,1),(g,-1)]:
                if h:
                    if i:q[(F-1)*(i-1)+h-1]+=k
                    q[(F-1)*(3+j)+h-1]-=k
            eq.append(q)
    ns=sp.Matrix(eq).nullspace();d=len(ns);l=3*(F-1)
    S=sp.Matrix([[int(v*sp.ilcm(*[z.q for z in h])) for v in h[:l]] for h in ns])
    S=(hermite_normal_form(S).inv()*S).lll()
    ids=S.rref()[1];a0=A[1:,1:].ravel()
    period=(sp.Matrix([int(a0[i]) for i in ids]).T*S[:,ids].inv_mod(m))%m
    assert all((int(u)-int(v))%m==0 for u,v in zip(period*S,a0))
    E=np.zeros((4,F,d),int);E[1:,1:]=np.array(S.T,int).reshape(3,F-1,d)
    E0=E-E.mean(1)[:,None,:];mu=-E0.mean(0);diff=E0+mu
    C=np.linalg.cholesky(diff.reshape(-1,d).T@diff.reshape(-1,d)/(4*F))
    return np.array(period,int).ravel(),E,mu,a[0],np.linalg.inv(C).T

def shapes(src,sec,dst,num,seed):
    c=json.load(open(src));m=len(c['hx'])//4;F=c['n']//m
    a,E,mu,off,T=geometry(c,sec);d=len(a);rng=np.random.default_rng(seed)
    print('voltage dimension',d,'map',a,'metric',T,flush=True)
    coords=np.array(list(itertools.product(range(-4,5),repeat=d)),dtype=int)
    res=coords@a%m;xyz=coords@T;lens=np.linalg.norm(xyz,axis=1)
    periods=xyz[(res==0)&(lens>1e-5)]
    periods=periods[np.argsort(np.linalg.norm(periods,axis=1))]
    cand=np.argsort(lens)[:min(16000,len(res))];xyz=xyz[cand];res=res[cand];order=np.argsort(res)
    xyz=xyz[order];part=np.searchsorted(res[order],np.arange(m));time=np.arange(m)
    cols=np.empty((4,m*F),int);rows=c['hx' if sec=='Z' else 'hz']
    for j,row in enumerate(rows):cols[j//m,row]=j%m
    orig=(np.array(rows[::m])%m)[:,0];rel=(orig-orig[0])%m
    forlist=range(num)
    with open(dst,'wb') as f:
        for it in forlist:
            axis=rng.integers(0,d);Q=np.empty((d,0))
            for j in range(axis):
                z=periods[rng.integers(0, min(len(periods),rng.choice([10,25,60,130])))].copy()
                z-=Q@(Q.T@z)
                if np.linalg.norm(z)>1e-6:Q=np.column_stack((Q,z/np.linalg.norm(z)))
            U,_,_=np.linalg.svd(Q,full_matrices=True) if Q.shape[1] else (np.eye(d),None,None)
            scales=rng.uniform(.8,1.2,d);scales[:Q.shape[1]]*=rng.choice([.035,.12,.30,.5]);tr=U*scales
            x=xyz@tr;center=rng.normal(size=d)*rng.uniform(.1,1.5);use_qubits=rng.random()<.62
            centers=(mu if use_qubits else E.mean(axis=1))@T
            scores=[]
            for j,cc in enumerate(centers):
                ds=((x+(cc-center)@tr)**2).sum(1);mins=np.minimum.reduceat(ds,part)
                scores.append(np.sqrt(mins[(time-(off[j] if use_qubits else -rel[j]))%m]))
            v=np.array(scores)
            if use_qubits:score=v.ravel()
            else:score=np.sort(v[np.arange(4)[:,None],cols],axis=0).T@rng.dirichlet([.5,.7,1.,1.1])
            score-=score.min();score/=max(1e-6,score.mean());np.clip(np.rint(score*6000),0,65535).astype('<u2').tofile(f)
if __name__=='__main__':shapes(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]))
