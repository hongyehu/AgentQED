from upper import *
import subprocess
def run(side,p,wmax,limit):
 m,L,g,A,B=load('code.json');N=L//p;pat=[]
 for F,tr in ((A,side=='X'),(B,side=='Z')):
  choices=[]
  for ids,E in prep(F,m,L,p,tr):
   if len(ids)>wmax or len(set(x//p for x in ids))!=len(ids):continue
   # With two active times in one output fibre a scalar multiplication can cancel still more.
   choices.append((ids,E))
  pat.append(choices)
 fn='metric'+side+str(p)
 with open(fn+'.in','w')as f:
  print(N,sum(map(len,pat)),file=f)
  for j,choices in enumerate(pat):
   for i,(ids,E) in enumerate(choices):
    print(j,i,len(ids),len(E),file=f)
    for e in E:print(*e,file=f)
 with open(fn+'.in')as fi,open(fn+'.out','w')as fo:subprocess.run(['./metric',str(limit),'175'],stdin=fi,stdout=fo,check=True)
 out=[]
 for ln in open(fn+'.out'):
  wt,t,a,b,*xs=map(int,ln.split());pairs=[]
  multiplier=sum(1<<(p*j) for j in ones(t))
  for choices,idx,F,tr in zip(pat,(a,b),(A,B),(side=='X',side=='Z')):
   ids,E=choices[idx];x=xs[:len(ids)];del xs[:len(ids)]
   u,v=integrate(F,m,L,p,tr,1,ids,x)
   vv=[]
   for h in v:
    h=conv(h,multiplier,L)
    for r in range(p):
     full=sum(1<<j for j in range(r,L,p))
     if (h&full).bit_count()>N//2:h^=full
    vv.append(h)
   pairs.append((u,vv))
  S=support(side,m,L,g,*pairs);print(side,p,wt,len(S),flush=True);out.append(S)
 json.dump(sorted(out,key=len),open(fn+'.json','w'))
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
