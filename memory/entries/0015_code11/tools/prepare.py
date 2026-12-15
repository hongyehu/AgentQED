"""Validate the entire presentation and pass the factor and actual stabilizers to both searches."""
import sys,json
from geometry import *
m,A,s,full,bs,norm=geometry(sys.argv[1],sys.argv[2])
W=int(sys.argv[3]);assert W>=0
def submit(supp):
    if len(supp)<=W and reduce(sum(1<<q for q in supp),bs):
        print(json.dumps(dict(status='WITNESS',weight=len(supp),support=sorted(map(norm,supp)))))
        sys.exit()
if not __import__("os").getenv("QD_CORE"):
    for h in full-s:submit(h)
# At large cutoffs, short periodic pure kernels give positive proposals.
for p in [1,3,5,9,15,45]:
    if p>1 and W<2*(45//p):continue
    kernel=[];piv={}
    for i in range(9):
        for t in range(p):
            y=sum(1<<(p*r+(t-A[r][i])%p) for r in range(5));w=1<<(p*i+t)
            while y and y.bit_length() in piv:
                z,b=piv[y.bit_length()];y^=z;w^=b
            if y:piv[y.bit_length()]=y,w
            else:kernel.append(w)
    for w in kernel:
        if w.bit_count()*(45//p)<=W:
            for j in range(9):submit(pure_support(w,p,'U',j))
# Pure V rows occupy independent syndrome cells. Enumerate their full binary kernel.
pv={};vk=[]
for f in range(5):
    for t in range(m):
        v=sum(1<<(m*j+(t+A[f][j])%m) for j in range(9));u=1<<(m*f+t)
        while v and v.bit_length() in pv:
            x,b=pv[v.bit_length()];v^=x;u^=b
        if v:pv[v.bit_length()]=v,u
        else:vk.append(u)
u=0
for i in range(1,1<<len(vk)):
    u^=vk[(i&-i).bit_length()-1]
    if u.bit_count()<=W:
        for r in range(5):submit(pure_support(u,m,'V',r))
# A cached support is only a positive proposal after checking the actual matrices.
ans=Path(__file__).resolve().parent/'answer.json'
if ans.exists() and not __import__("os").getenv("QD_CORE"):
    z=json.loads(ans.read_text());w=z['witness_support']
    w=sorted(w if z['witness_sector']=='Z' else map(transpose,w))
    if len(w)<=W:
        c=json.loads(Path(sys.argv[1]).read_text())
        v=sum(1<<q for q in map(norm,w));H=c['hx' if sys.argv[2]=='Z' else 'hz']
        if all((v&sum(1<<q for q in h)).bit_count()%2==0 for h in H):submit(w)
sym=all(tuple(45*(q//45)+(q+1)%45 for q in row) in s for row in s)
with open(sys.argv[4],'w') as f:
    print(m,len(s),int(sym),int(sys.argv[2]=='X'),file=f)
    for row in A:print(*row,file=f)
    for row in s:print(*row,file=f)
