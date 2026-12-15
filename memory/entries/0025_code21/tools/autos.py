import itertools,json
d=json.load(open('code.json')); h=d['hx']; z=d['hz']; L=89
def offsets(row):
    return {q//L:q%L for q in row}
def get(h):
    return [[offsets(h[L*c])[i] for i in range(12)] for c in range(4)]
a=get(h); zz=set(tuple(sorted(row)) for row in z)
autos=[]
for pi in itertools.permutations(range(4)):
    v=[tuple((a[pi[c]][f]-a[pi[0]][f])%L for c in range(1,4)) for f in range(12)]
    lookup={w:f for f,w in enumerate(v)}
    if len(lookup)<12: raise ValueError('nonunique columns')
    for m in range(1,L):
        w=[tuple(m*(a[c][f]-a[0][f])%L for c in range(1,4)) for f in range(12)]
        for j in range(12):
            shift=[(v[j][c]-w[0][c])%L for c in range(3)]
            perm=[lookup.get(tuple((ww[c]+shift[c])%L for c in range(3))) for ww in w]
            if None in perm: continue
            b=[(a[pi[0]][perm[f]]-m*a[0][f])%L for f in range(12)]
            def T(q):
                f,t=divmod(q,L)
                return perm[f]*L+(m*t+b[f])%L
            if all(tuple(sorted(T(q) for q in row)) in zz for row in z):
                autos.append((pi,m,perm,b))
print(len(autos),autos)
json.dump(autos,open('autos.json','w'))
