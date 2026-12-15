"""Construct mixed-block logicals in two intersecting strips of a bivariate bicycle code."""
import json
import sys

from gf2 import basis, bits, nontrivial, xor_bits
from prep_cert import torus_shape


def restricted_kernel(sites, columns):
    pivots = {}
    generators = []
    for q in sites:
        syndrome, support = columns[q], 1 << q
        while syndrome and syndrome.bit_length() in pivots:
            old, word = pivots[syndrome.bit_length()]
            syndrome ^= old
            support ^= word
        if syndrome:
            pivots[syndrome.bit_length()] = syndrome, support
        else:
            generators.append(support)
    return generators


def construct(code, sector, cutoff):
    checks, stabilizers = ((code['hx'], code['hz']) if sector == 'Z'
                           else (code['hz'], code['hx']))
    n = code['n']
    shape = torus_shape(n, checks)
    if shape is None or any(size % 3 for size in shape):
        return
    height, width = shape
    half = height * width
    offsets = [[divmod(q % half, width) for q in checks[0] if q // half == b]
               for b in (0, 1)]
    # Identify which qubit block preserves the row residue and which preserves the column residue.
    for horizontal in (0, 1):
        if (len({i % 3 for i, j in offsets[horizontal]}) == 1 and
                len({j % 3 for i, j in offsets[1-horizontal]}) == 1):
            break
    else:
        return

    columns = [0] * n
    for r, row in enumerate(checks):
        for q in row:
            columns[q] |= 1 << r
    stabilizer_basis = basis(xor_bits(row) for row in stabilizers)
    vertical_strip = [(1-horizontal)*half+i*width+j for i in range(height)
                      for j in range(0, width, 3)]
    sites = vertical_strip.copy()
    for i in range(0, height, 3):
        sites.extend(horizontal*half+i*width+j for j in range(width))
        generators = restricted_kernel(sites, columns)
        if len(generators) > 20:
            break
        # Visit every nonzero kernel combination on this strip pair in Gray-code order.
        word = 0
        for t in range(1, 1 << len(generators)):
            word ^= generators[(t & -t).bit_length()-1]
            if word.bit_count() <= cutoff and nontrivial(word, stabilizer_basis):
                support = list(bits(word))
                occupied = set(support)
                assert all(len(occupied.intersection(row)) % 2 == 0 for row in checks)
                print(f"strip rows {i//3+1}, restricted dimension {len(generators)}", file=sys.stderr)
                return support


if __name__ == '__main__':
    code = json.load(open(sys.argv[1]))
    sector = sys.argv[2]
    if sector not in ('X', 'Z'):
        raise ValueError('expected X or Z')
    support = construct(code, sector, int(sys.argv[3]))
    if support is not None:
        print(json.dumps(dict(status='WITNESS', weight=len(support), support=support)))
