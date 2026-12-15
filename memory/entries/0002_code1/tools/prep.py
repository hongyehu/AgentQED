"""Validate the slice coordinates and write the searcher's binary input."""
import argparse
from array import array
import json
import struct


def coordinates(v, sector):
    axes = (v & 7, v >> 3 & 7, v >> 6)
    if sector == 'Z':
        return axes
    return tuple(sum(((x >> i) & 1) << j for j, x in enumerate(axes)) for i in range(3))


def prepare(code, sector, path):
    n = code['n']
    lift, remainder = divmod(n, 512)
    if remainder or lift < 1 or n > 65536:
        raise ValueError('grid size exceeds binary representation')
    checks, stabs = (code['hx'], code['hz']) if sector == 'Z' else (code['hz'], code['hx'])
    coords = [coordinates(v, sector) for v in range(512)]
    by_line = {}
    for row in checks:
        # Sort so that the first fibre offset anchors a common cyclic shift.
        sites = sorted(divmod(q, lift) for q in row)
        base = tuple(b for b, t in sites)
        cs = list(zip(*(coords[b] for b in base)))
        sizes = [len(set(c)) for c in cs]
        if sorted(sizes) != [1, 1, 8] or len(sites) != 8:
            raise ValueError('syndrome row is not a grid line')
        axis = sizes.index(8)
        key = (axis, base)
        offsets = tuple((t - sites[0][1]) % lift for b, t in sites)
        expected, shifts = by_line.setdefault(key, (offsets, set()))
        if expected != offsets or sites[0][1] in shifts:
            raise ValueError('inconsistent lifted line')
        shifts.add(sites[0][1])
    if len(by_line) != 192 or any(len(shifts) != lift for _, shifts in by_line.values()):
        raise ValueError('incomplete syndrome lines')
    offsets = [[None] * 3 for _ in coords]
    for (axis, base), (line_offsets, _) in by_line.items():
        for b, t in zip(base, line_offsets):
            offsets[b][axis] = t
    if any(None in o for o in offsets):
        raise ValueError('incomplete grid')
    stab_set = {tuple(sorted(row)) for row in stabs}
    if any(len(set(row)) != 8 or min(row) < 0 or max(row) >= n for row in stabs):
        raise ValueError('invalid stabilizer row')
    # Only use symmetry actually present on the stabilizer side, even on controls.
    step = next(s for s in range(1, lift + 1) if lift % s == 0 and all(
        tuple(sorted(q // lift * lift + (q + s) % lift for q in row)) in stab_set for row in stab_set))
    triples = array('H', [0]) * (3 * n)
    for base, ((a,b,c), (oa,ob,oc)) in enumerate(zip(coords, offsets)):
        for t in range(lift):
            h = (t + oa) % lift
            i = 3 * (((a * 8 + b) * 8 + c) * lift + t)
            triples[i:i+3] = array('H', (base * lift + h, b * lift + (h-oc) % lift,
                                           (8 + c) * lift + (h-ob) % lift))
    with open(path, 'wb') as f:
        f.write(struct.pack('=III', n, len(stab_set), step))
        triples.tofile(f)
        for row in sorted(stab_set):
            array('H', row).tofile(f)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('file')
    parser.add_argument('sector',choices=['X','Z'])
    parser.add_argument('output')
    args = parser.parse_args()
    with open(args.file) as f:
        prepare(json.load(f),args.sector,args.output)
