"""Look for low-weight logicals that repeat along one torus translation."""
import json
import math
import sys
from prep_cert import torus_shape, translate
from torus_upper import basis, bits, nontrivial, xor_bits


def find(code, sector, limit, max_orbits=None):
    checks, stabs = (code['hx'],code['hz']) if sector == 'Z' else (code['hz'],code['hx'])
    n = code['n']
    shape = torus_shape(n, checks)
    if shape is None:
        return None
    h, w = shape
    stabilizers = basis(xor_bits(r) for r in stabs)
    groups = {}
    for i in range(h):
        for j in range(w):
            order = math.lcm(h//math.gcd(h,i), w//math.gcd(w,j))
            if 3 <= order <= limit:
                g = tuple(sorted((i*t%h,j*t%w) for t in range(order)))
                groups[g] = order
    for g, order in sorted(groups.items(),key=lambda item:-item[1]):
        orbit_id = {}
        orbits = []
        for q in range(n):
            if q in orbit_id:
                continue
            orbit = [translate(q,di,dj,shape) for di,dj in g]
            for u in orbit:
                orbit_id[u] = len(orbits)
            orbits.append(orbit)
        # One representative equation per translated check orbit suffices on periodic supports.
        rows = [xor_bits(orbit_id[u] for u in checks[o[0]]) for o in orbits if o[0] < n//2]
        inc = [0]*len(orbits)
        for i, row in enumerate(rows):
            for v in bits(row):
                inc[v] |= 1 << i
        budget = limit//order
        if max_orbits is not None:
            budget = min(budget, max_orbits)
        def dfs(chosen, syndrome, unused, left):
            if not syndrome:
                s = [q for v in bits(chosen) for q in orbits[v]]
                return sorted(s) if nontrivial(xor_bits(s),stabilizers) else None
            if not left or syndrome.bit_count() > 3*left:
                return None
            allocated = 0
            need = 0
            pivot = None
            for r in bits(syndrome):
                opts = rows[r] & unused
                if not opts:
                    return None
                # Odd checks with disjoint candidate sets require distinct additions.
                if not (opts & allocated):
                    allocated |= opts
                    need += 1
                    if need > left:
                        return None
                if pivot is None or opts.bit_count() < pivot.bit_count():
                    pivot = opts
            for v in bits(pivot):
                bit = 1 << v
                unused ^= bit
                found = dfs(chosen|bit,syndrome^inc[v],unused,left-1)
                if found is not None:
                    return found
            return None
        # On the full code a torus translation can move one occupied orbit to a block origin.
        for q in [0,n//2]:
            v = orbit_id[q]
            s = dfs(1<<v,inc[v],((1<<len(orbits))-1)^(1<<v),budget-1)
            if s:
                print('orbit order',order,'group',g,'weight',len(s),file=sys.stderr)
                return s


if __name__ == '__main__':
    code = json.load(open(sys.argv[1]))
    sector = sys.argv[2]
    limit = int(sys.argv[3])
    verdict_mode = sys.argv[4:] == ['--positive']
    # Cap this optional construction's orbit count. A miss falls through to the complete search.
    support = find(code, sector, limit, max_orbits=10 if verdict_mode else None)
    if verdict_mode:
        if support is not None:
            checks, stabs = (code['hx'], code['hz']) if sector == 'Z' else (code['hz'], code['hx'])
            occupied = set(support)
            assert len(support) == len(occupied) <= limit
            assert all(len(occupied.intersection(row)) % 2 == 0 for row in checks)
            assert nontrivial(xor_bits(support), basis(xor_bits(row) for row in stabs))
            print(json.dumps(dict(status='WITNESS', weight=len(support), support=support)))
    else:
        print(json.dumps(support))
