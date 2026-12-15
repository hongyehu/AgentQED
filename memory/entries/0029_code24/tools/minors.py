"""Try to construct a verified four-block logical. Silence means this heuristic found none."""
import itertools
import json
import subprocess
import sys
from collections import Counter

import numpy as np


def kernel_basis(support, incidence):
    pivots = {}
    dependencies = []
    for i, q in enumerate(support):
        syndrome = sum(1 << check for check in incidence[q])
        subset = 1 << i
        while syndrome and (lead := syndrome.bit_length()) in pivots:
            old_syndrome, old_subset = pivots[lead]
            syndrome ^= old_syndrome
            subset ^= old_subset
        if syndrome:
            pivots[syndrome.bit_length()] = syndrome, subset
        else:
            dependencies.append(subset)
    return dependencies


def search(path, sector, cutoff):
    with open(path) as source:
        data = json.load(source)
    rows = data['hx' if sector == 'Z' else 'hz']
    modulus = data['n'] // 12
    incidence = [[] for _ in range(data['n'])]
    for i, row in enumerate(rows):
        for q in row:
            incidence[q].append(i)

    def compose(u, v):
        return u[0]*v[0] % modulus, (u[0]*v[1]+u[1]) % modulus

    def inverse(u):
        a = pow(u[0], -1, modulus)
        return a, -a*u[1] % modulus

    forward = []
    for j in range(3):
        row0, row1 = rows[j*modulus:j*modulus+2]
        forward.append([inverse(((y-x) % modulus, x % modulus)) for x, y in zip(row0, row1)])

    def valid(support):
        invocation = ['kit', 'verify', path, '--sector', sector, '--support', ','.join(map(str, support))]
        return json.loads(subprocess.check_output(invocation))['nontrivial_logical']

    # Try contiguous pure minors first. Every candidate is checked on the actual physical input.
    columns = sorted(itertools.combinations(range(12), 4),
                     key=lambda c: (c[-1]//6-c[0]//6, c[-1]-c[0]))
    for cols in columns:
        gauge = [[compose(compose(forward[0][cols[0]], inverse(forward[j][cols[0]])),
                          compose(forward[j][b], inverse(forward[0][b])))
                  for b in cols] for j in range(3)]
        terms = []
        for v, b in enumerate(cols):
            terms.append([compose(inverse(forward[0][b]),
                                  compose(gauge[0][i], compose(gauge[1][j], gauge[2][k])))
                          for i, j, k in itertools.permutations(set(range(4))-{v})])
        for divisor in (1, 2, 3, 4, 8, 16):
            if modulus % divisor:
                continue
            m = modulus // divisor
            origins = np.arange(m)
            positions = np.array([[(a*origins+o) % m for a, o in row] for row in terms])
            good = np.ones(m, dtype=bool)
            for j in range(3):
                checks = np.sort(np.concatenate([(forward[j][b][0]*positions[i]+forward[j][b][1]) % m
                                                for i, b in enumerate(cols)]), axis=0)
                good &= np.all(checks[::2] == checks[1::2], axis=0)
            for origin in np.flatnonzero(good):
                counter = Counter((b, int(t)) for b, block in zip(cols, positions[:, :, origin]) for t in block)
                base = sorted(x for x, multiplicity in counter.items() if multiplicity % 2)
                if not base:
                    continue
                if divisor == 1:
                    support = [b*modulus+t for b,t in base]
                    if len(support) <= cutoff and valid(support):
                        return support, (cols, m, int(origin))
                    continue
                allowed = [b*modulus+x for b,t in base for x in range(t, modulus, m)]
                dependencies = kernel_basis(allowed, incidence)
                if len(dependencies) > 12:
                    continue
                picked = 0
                for k in range(1, 1 << len(dependencies)):
                    picked ^= dependencies[(k & -k).bit_length()-1]
                    if picked.bit_count() <= cutoff:
                        support = sorted(q for j, q in enumerate(allowed) if picked >> j & 1)
                        if valid(support):
                            return support, (cols, m, int(origin))
    return None


if __name__ == '__main__':
    result = search(sys.argv[1], sys.argv[2], int(sys.argv[3]))
    if result:
        support, construction = result
        print('minor columns, modulus, origin', construction, file=sys.stderr)
        print(json.dumps(dict(status='WITNESS', weight=len(support), support=support)))
