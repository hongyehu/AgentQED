"""Enumerate small base polygons closed in all three row classes, then lift their connected components."""
import json
import subprocess
import sys
from collections import defaultdict

def scan(code, sector, cutoff=8):
    n=code['n']
    H=code['hx' if sector=='Z' else 'hz']
    L=64
    m=len(H)//L
    base=[tuple(q//L for q in row) for row in H[::L]]
    inc=[[] for _ in range(n//L)]
    for i,row in enumerate(base):
        assert len(set(row))==len(row)
        for q in row: inc[q].append(i)
    cols=[sum(1<<c for c in rows) for rows in inc]
    offs=[dict((q//L,q%L) for q in row) for row in H[::L]]
    for i,row in enumerate(H):
        assert sorted(row)==sorted(q*L+(b+i%L)%L for q,b in offs[i//L].items())
    best={}
    seen=0
    def lift(sel):
        nonlocal seen
        graph=defaultdict(list)
        for c in set(r for f in sel for r in inc[f]):
            pair=[q for q in sel if c in inc[q]]
            if len(pair)!=2: return
            i,j=pair
            graph[i].append((j,offs[c][j]-offs[c][i]))
            graph[j].append((i,offs[c][i]-offs[c][j]))
        s={(sel[0],0)}
        queue=list(s)
        for i,t in queue:
            for j,d in graph[i]:
                v=(j,(t+d)%L)
                if v not in s:
                    s.add(v);queue.append(v)
        seen+=1
        w=len(s)
        if w<=32: best.setdefault(w,[]).append(sorted(i*L+t for i,t in s))
    def rec(sel,sy,ban,root):
        if not sy: lift(sel);return
        left=cutoff-len(sel)
        if any(((sy>>(i*(m//3)))&((1<<(m//3))-1)).bit_count()>left for i in range(3)):return
        allowed=None
        b=sy
        while b:
            bit=b&-b;c=bit.bit_length()-1;b^=bit
            v=[j for j in base[c] if j>=root and not (ban>>j)&1]
            if not v:return
            if allowed is None or len(v)<len(allowed):allowed=v
        for j in allowed:
            ban |= 1<<j
            rec(sel+[j],sy^cols[j],ban,root)
    for f in range(n//L):rec([f],cols[f],1<<f,f)
    print(sector,'closed degree-two base supports',seen,'short lifts',{w:len(a) for w,a in best.items()},flush=True)
    # Reduce by the actual stabilizer span before invoking kit on the lightest candidate.
    basis={}
    for row in code['hz' if sector=='Z' else 'hx']:
        v=sum(1<<q for q in row)
        while v and v.bit_length() in basis:v^=basis[v.bit_length()]
        if v:basis[v.bit_length()]=v
    for w,sups in sorted(best.items()):
        for a in sups:
            v=sum(1<<q for q in a)
            while v and v.bit_length() in basis:v^=basis[v.bit_length()]
            if v:return a
if __name__=='__main__':
    code=json.load(open('code.json'))
    for s in ['X','Z']:
        a=scan(code,s,int(sys.argv[1]) if len(sys.argv)>1 else 8)
        if a:
            v=json.loads(subprocess.check_output(['kit','verify','code.json','--sector',s,'--support',','.join(map(str,a))]))
            assert v['nontrivial_logical']
            json.dump(a,open('lift_'+s+'.json','w'))
            ans=json.load(open('answer.json'))
            if len(a)<ans['d_upper'] or (len(a)==ans['d_upper'] and ans['d_lower']<=2 and not ans['certified']):
                ans.update(d_upper=len(a),witness_sector=s,witness_support=a,best_guess=len(a),method='A connected lift of a closed base configuration gives the verified upper bound. A covering class forces all kernel weights to be even.')
                json.dump(ans,open('answer.json','w'),indent=2)
            print(v,flush=True)
