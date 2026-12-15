"""Regenerate a positive witness by shortening the actual input to a saved set of checks."""
import sys,json,itertools,subprocess
from pathlib import Path
def build():
    code=json.load(open('code.json'));a=json.load(open('answer.json'));p=a['witness_support'];ex=json.load(open('sym.json'))['exchange'];out={}
    for s,v in [('Z',p),('X',[ex[q] for q in p])]:
        h=code['hx' if s=='Z' else 'hz'];m=len(h)//4;u=set(v)
        occupied=[[r for r in range(i*m,(i+1)*m) if u.intersection(h[r])] for i in range(4)]
        out[s]=sorted(occupied,key=len)[:2]
    Path('templates.json').write_text(json.dumps(out))
def search(src,s,cap):
    c=json.load(open(src));h=c['hx' if s=='Z' else 'hz'];n=c['n'];column=[0]*n
    for i,r in enumerate(h):
        for q in r:column[q]|=1<<i
    for rows in json.loads(Path(__file__).with_name('templates.json').read_text())[s]:
        if max(rows)>=len(h):continue
        basis={};ker=[]
        for q in sorted({q for r in rows for q in h[r]}):
            x=1<<q;v=column[q]
            while v:
                j=v.bit_length()-1
                if j not in basis:basis[j]=(v,x);break
                z,y=basis[j];v^=z;x^=y
            if not v:ker.append(x)
        if len(ker)>16:continue
        x=0
        for k in range(1,1<<len(ker)):
            x^=ker[(k&-k).bit_length()-1]
            if x.bit_count()>cap:continue
            p=[q for q in range(n) if x>>q&1]
            result=json.loads(subprocess.check_output(['kit','verify',src,'--sector',s,'--support',','.join(map(str,p))]))
            if result['nontrivial_logical']:return dict(status='WITNESS',weight=len(p),support=p)
if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1]=='build':build()
    else:
        ans=search(sys.argv[1],sys.argv[2],int(sys.argv[3]))
        if ans:print(json.dumps(ans))
        else:sys.exit(1)
