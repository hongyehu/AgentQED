"""Enumerate the exact one-block kernels component by component."""
import json
import sys
from collections import defaultdict
from gf2 import basis, bits, xor_bits, nontrivial


def search(code, sector):
    n = code["n"]
    checks, stabs = (code["hx"], code["hz"]) if sector == "Z" else (code["hz"], code["hx"])
    stab = basis(xor_bits(r) for r in stabs)
    cols = [[] for _ in range(n)]
    for i, row in enumerate(checks):
        for q in row:
            cols[q].append(i)
    best = None
    for block in range(2):
        unseen = set(range(block*n//2, (block+1)*n//2))
        while unseen:
            seed = min(unseen)
            component = [seed]
            unseen.remove(seed)
            for q in component:
                for r in cols[q]:
                    for v in checks[r]:
                        if v in unseen:
                            unseen.remove(v)
                            component.append(v)
            piv = {}
            kernels = []
            for q in component:
                x, word = xor_bits(cols[q]), 1<<q
                while x and x.bit_length() in piv:
                    a, b = piv[x.bit_length()]
                    x ^= a
                    word ^= b
                if x:
                    piv[x.bit_length()] = x, word
                else:
                    kernels.append(word)
            if len(kernels)>22:
                continue
            word = 0
            counts = defaultdict(int)
            for i in range(1, 1<<len(kernels)):
                word ^= kernels[(i&-i).bit_length()-1]
                if not nontrivial(word, stab):
                    continue
                counts[word.bit_count()] += 1
                if best is None or word.bit_count() < best.bit_count():
                    best = word
            print("block",block,"component",seed,"size",len(component),"logical weights",dict(sorted(counts.items())),file=sys.stderr)
    return list(bits(best)) if best else None


if __name__ == "__main__":
    code = json.load(open(sys.argv[1]))
    sector = sys.argv[2]
    if sector not in ("X", "Z"):
        raise ValueError("expected sector X or Z")
    support = search(code, sector)
    if len(sys.argv) == 3:
        print(json.dumps(support))
    elif support is not None and len(support) <= int(sys.argv[3]):
        checks, stabs = (code["hx"], code["hz"]) if sector == "Z" else (code["hz"], code["hx"])
        occupied = set(support)
        assert len(occupied) == len(support)
        assert all(len(occupied.intersection(row)) % 2 == 0 for row in checks)
        assert nontrivial(xor_bits(support), basis(xor_bits(r) for r in stabs))
        print(json.dumps(dict(status="WITNESS", weight=len(support), support=support)))
