"""Search the equality graphs on pairs of qubit types in the 10-type lift."""
import json
import sys
from itertools import combinations

def find_pair(code,sector,cutoff):
    checks,stabs=(code['hx'],code['hz']) if sector=='Z' else (code['hz'],code['hx'])
    n=code['n']
    if n%160: return
    length=n//160
    def kind(q):
        f=q//length
        return (f//80)*5 + (f%5)
    matching=[sorted(r,key=kind) for r in checks]
    if any([kind(q) for q in row]!=list(range(10)) for row in matching):return
    basis={}
    for row in stabs:
        v=sum(1<<q for q in row)
        while v and v.bit_length() in basis:v^=basis[v.bit_length()]
        if v:basis[v.bit_length()]=v
    best=None
    for i,j in combinations(range(10),2):
        parent={}
        def root(q):
            while parent[q]!=q:
                parent[q]=parent[parent[q]];q=parent[q]
            return q
        for row in matching:
            a,b=row[i],row[j]
            parent.setdefault(a,a); parent.setdefault(b,b)
            a,b=root(a),root(b)
            if a!=b:parent[a]=b
        groups={}
        for q in parent:groups.setdefault(root(q),[]).append(q)
        for a in groups.values():
            if len(a)>cutoff or (best and len(a)>=len(best)):continue
            v=sum(1<<q for q in a)
            while v and v.bit_length() in basis:v^=basis[v.bit_length()]
            if v:best=sorted(a)
    return best

if __name__=='__main__':
    path,sector,cutoff=sys.argv[1:]
    a=find_pair(json.load(open(path)),sector,int(cutoff))
    if a:
        print(json.dumps(dict(status='WITNESS',weight=len(a),support=a)))
    else:
        sys.exit(1)
