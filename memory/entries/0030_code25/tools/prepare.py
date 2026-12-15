"""Read both actual row sets; build the kernel, stabilizer quotient and cyclic check order."""
import json
import math
import sys

def mask(row):
    return sum(1 << q for q in row)

def insert(basis, x):
    while x:
        i = x.bit_length() - 1
        if i not in basis:
            basis[i] = x
            return
        x ^= basis[i]

def remainder(basis, x):
    # Eliminate every pivot: the resulting quotient coordinates are linear in x.
    for i in sorted(basis, reverse=True):
        if x >> i & 1:
            x ^= basis[i]
    return x

def build(code, sector, stream):
    n = code['n']
    assert sector in ('X', 'Z') and n % 2 == 0 and n <= 256
    m = n // 2
    checks, stabs = (code['hx'],code['hz']) if sector=='Z' else (code['hz'],code['hx'])
    assert len(checks) == m
    assert all(len(set(row)) == len(row) and all(0 <= q < n for q in row) for row in checks+stabs)
    def shifted(row, t):
        return tuple(sorted((q//m)*m+(q+t)%m for q in row))
    checkset = {tuple(sorted(r)) for r in checks}
    rows = [shifted(checks[0], t) for t in range(m)]
    assert len(checkset) == m and set(rows) == checkset
    stabset = {tuple(sorted(r)) for r in stabs}
    invariant = all(shifted(r,1) in stabset for r in stabs)
    deg = [sum(q in r for r in rows) for q in range(n)]
    assert min(deg) == max(deg) and deg[0] % 2 == 1
    cr = list(map(mask,rows))
    cb = {}
    for c in cr:
        insert(cb,c)
    for s in map(mask,stabs):
        assert all((s & c).bit_count()%2 == 0 for c in cr)
    kernel = []
    for q in range(n):
        if q in cb:
            continue
        v = 1 << q
        for i in sorted(cb):
            if (v & cb[i]).bit_count() % 2:
                v |= 1 << i
        kernel.append(v)
    sb = {}
    for r in stabs:
        insert(sb, mask(r))
    # Compact the distinct remainder vectors into at most 64 quotient bits when possible.
    enc = {}
    tags = []
    for word in kernel:
        v = remainder(sb,word)
        sig = 0
        while v:
            i = v.bit_length()-1
            if i not in enc:
                enc[i] = (v, 1<<len(enc))
            x, label = enc[i]
            v ^= x
            sig ^= label
        tags.append(sig)
    track = invariant and len(enc) <= 64
    # Favor orderings whose early intervals of empty checks erase many distinct coordinates.
    def ordering_score(step):
        seen = 0
        score = 0
        for j in range(min(32,m)):
            seen |= cr[j*step % m]
            if j >= 11:
                score += seen.bit_count()
        return score
    step = max((k for k in range(1,m) if math.gcd(k,m)==1), key=ordering_score)
    def limbs(v):
        return [(v >> k) & ((1<<64)-1) for k in (0,64,128,192)]
    print(n,m,deg[0],step,int(track),int(invariant),len(kernel),len(sb),file=stream)
    for j in range(m):
        r = rows[j*step % m]
        print(len(r), *r,file=stream)
    for v,s in zip(kernel,tags):
        print(*limbs(v),s if track else 0,file=stream)
    for i,r in sb.items():
        print(i,*limbs(r),file=stream)
    return step

if __name__ == '__main__':
    with open(sys.argv[1]) as f:
        build(json.load(f),sys.argv[2],sys.stdout)
