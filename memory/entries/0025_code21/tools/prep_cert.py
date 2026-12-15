"""Build the exact search input from the supplied CSS matrices."""
import json
import sys


def translation_length(n, sides):
    """Return the length of a verified contiguous-fibre shift preserving both halves."""
    candidates = []
    if n % 12 == 0:
        candidates.append(n // 12)
    if n % 2 == 0:
        candidates.extend(m for m in range(n // 2, 1, -1) if (n // 2) % m == 0)
    row_sets = [{tuple(sorted(row)) for row in side} for side in sides]
    for m in dict.fromkeys(candidates):
        if m <= 1:
            continue
        shift = [(q // m) * m + (q + 1) % m for q in range(n)]
        if all({tuple(sorted(shift[q] for q in row)) for row in side} == original
               for side, original in zip(sides, row_sets)):
            return m
    return 1


def prepare(code, sector, output):
    if sector not in ('X', 'Z'):
        raise ValueError('expected sector X or Z')
    checks, stabilizers = (code['hx'], code['hz']) if sector == 'Z' else (code['hz'], code['hx'])
    n = code['n']
    if not all(len(row) == len(set(row)) == 12 and all(0 <= q < n for q in row)
               for row in checks + stabilizers):
        raise ValueError('this polygon solver expects weight-twelve generator rows')
    columns = [[] for _ in range(n)]
    for i, row in enumerate(checks):
        for q in row:
            columns[q].append(i)
    if not all(len(column) == 4 for column in columns):
        raise ValueError('the syndrome side must have column degree four')
    # Four weight-twelve checks through q contain 45 distinct qubits exactly when no pair shares a second qubit.
    if not all(len({other for c in column for other in checks[c]}) == 45 for column in columns):
        raise ValueError('syndrome columns must be free of Tanner squares')
    if len(checks)%4 or any(sorted(c//(len(checks)//4) for c in col)!=[0,1,2,3] for col in columns):
        raise ValueError("expected four consecutive covering classes")
    m = translation_length(n, (checks, stabilizers))
    with open(output, 'w') as f:
        print(n, len(checks), len(stabilizers), m, int(m > 1), file=f)
        for row in checks + stabilizers:
            print(*row, file=f)


if __name__ == '__main__':
    with open(sys.argv[1]) as stream:
        prepare(json.load(stream), sys.argv[2], sys.argv[3])
