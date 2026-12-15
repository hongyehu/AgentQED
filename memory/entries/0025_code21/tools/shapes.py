"""Periodic patch orders from singular vectors of the twelve-fibre incidence matrix."""
import json,sys,numpy as np
def build(code,sector,output,count,seed):
    c=json.load(open(code));H=c['hx' if sector=='Z' else 'hz']
    m=len(H)//4;F=c['n']//m;E=np.array(H[::m])%m
    rng=np.random.default_rng(seed)
    freqs=np.arange(1,(m+1)//2)
    phase=np.exp(-2j*np.pi*freqs[:,None,None]*E/m)
    U,S,Vh=np.linalg.svd(phase,full_matrices=False)
    rank=np.argsort(-S[:,0]);print("top frequencies",list(zip(freqs[rank[:10]],np.round(S[rank[:10],0],2))),flush=True)
    waves=np.exp(2j*np.pi*freqs[:,None]*np.arange(m)/m)
    cols=np.empty((4,c['n']),int)
    for j,row in enumerate(H):cols[j//m,row]=j%m
    with open(output,'wb') as f:
        for i in range(count):
            k=int(rng.integers(1,6));idx=rng.choice(rank[:int(rng.integers(k, min(40,len(rank))+1))],size=k,replace=False)
            if i<len(rank)*2:k=1;idx=rank[i//2:i//2+1]
            # Each row phase should approximately agree on incident checks along a low Fourier mode.
            rc=U[idx,:,0].conj();rc/=np.maximum(1e-9,abs(rc))
            # With H(k)[r,f]=exp(-ikE), the singular vector phase on checks is exp(+ik*r)*conj(U).
            rc=rc.copy()
            angle=np.angle(rc[:,:,None]*waves[idx,None,:])+rng.normal(0,rng.choice([0,.15,.45,1.1]),(k,4,1))+rng.uniform(-np.pi,np.pi,(k,1,1))
            if rng.random()<.65:
                v=np.abs(np.angle(np.exp(1j*angle)))/np.pi
                w=rng.uniform(.3,1.1,(k,1,1));v=(v*w).max(0) if rng.random()<.6 else (v*w).mean(0)
            else:
                w=rng.normal(size=(k,1,1));x=np.sum(np.cos(angle)*w,axis=0)/np.linalg.norm(w)
                v=abs(x-rng.uniform(-.45,.45)) if rng.random()<.55 else x
            per=np.sort(v[np.arange(4)[:,None],cols],axis=0)
            score=per.T@rng.dirichlet([.3,.5,1.,1.4])
            score-=score.min();score/=max(1e-8,score.mean())
            np.minimum(65535,np.rint(score*6000)).astype('<u2').tofile(f)
if __name__=='__main__':build(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]))
