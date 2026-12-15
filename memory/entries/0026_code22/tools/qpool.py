import sys,random,os,json,inspect,subprocess,collections
from upper import *
def run(side,p,R):
 m,L,g,A,B=load('code.json');sector=side;n=R//p;rng=random.Random(42191+p);groups=[]
 code=inspect.getsource(prep).replace('def prep(', 'def wide(').replace('>13:', '>24:')
 env=globals().copy();exec(code,env);wide=env['wide']
 for F,tr in ((A,side=='X'),(B,side=='Z')):
  pool=list(wide(F,m,R,p,tr));allp=set()
  for k in range(1,max(2,n//2+1),2):
   for ids,E in pool:
    for trial in range(6):
     if trial==0:x=[0]*len(ids)
     elif trial==5:x=[rng.randrange(n) for _ in ids]
     else:_,x=adjust(ids,E,n,k,1,rng)
     u,v=integrate(F,m,R,p,tr,k,ids,x);at=next(z for z in u if z)
     sh=(at&-at).bit_length()-1;mask=(1<<R)-1
     values=tuple((z>>sh|z<<(R-sh))&mask for z in u+v)
     allp.add((k,*values))
   allp.add((k,*([0]*30)))
  groups.append(allp)
 fn=f'qpool{side}.{p}.{R}'
 with open(fn+'.in','w')as f:
  print(*([0]*180),file=f);print(len(groups[0]),len(groups[1]),180,file=f)
  for gp in groups:
   for a in gp:print(*a,file=f)
 with open(fn+'.in')as fi,open(fn+'.out','w')as fo:
  subprocess.run(['./complement',str(p),str(R),side],stdin=fi,stdout=fo,check=True)
 out=[list(map(int,ln.split()))[1:] for ln in open(fn+'.out')]
 print(side,p,R,[len(s) for s in out],flush=True)
 json.dump(out,open(f'real{side}quot{p}.{R}.json','w'))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
