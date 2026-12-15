"""Independent bounded search on the supplied Tanner graph, for cross-checks."""
import json
import sys
import time


def search(code, sector, cutoff):
    start = time.perf_counter()
    checks, stabs = (code["hx"], code["hz"]) if sector == "Z" else (code["hz"], code["hx"])
    n = code["n"]
    columns = [0] * n
    for i, row in enumerate(checks):
        for q in row:
            columns[q] ^= 1 << i
    max_degree = max(x.bit_count() for x in columns)
    basis = {}
    for row in stabs:
        v = sum(1 << q for q in row)
        while v:
            p = v.bit_length() - 1
            if p not in basis:
                basis[p] = v
                break
            v ^= basis[p]
    nodes = 0

    def visit(root, support, syndrome, left):
        nonlocal nodes
        nodes += 1
        if not syndrome:
            v = sum(1 << q for q in support)
            while v and v.bit_length() - 1 in basis:
                v ^= basis[v.bit_length() - 1]
            if v:
                return sorted(support)
            # A minimum logical has no proper zero-syndrome subset: it or its complement would be a smaller logical.
            return None
        # Each remaining qubit can cancel at most max_degree outstanding checks.
        if syndrome.bit_count() > max_degree * left or left == 0:
            return None
        r = (syndrome & -syndrome).bit_length() - 1
        # Some unused qubit of this odd check belongs to any zero-syndrome completion.
        for q in checks[r]:
            # Start each candidate at its least qubit, so smaller indices are unnecessary.
            if q > root and q not in support:
                ans = visit(root, support + (q,), syndrome ^ columns[q], left - 1)
                if ans is not None:
                    return ans
        return None

    ans = None
    if cutoff > 0:
        for q in range(n):
            ans = visit(q, (q,), columns[q], cutoff - 1)
            if ans is not None:
                break
    print(f"generic nodes={nodes} seconds={time.perf_counter()-start:.6f} cores=1", file=sys.stderr)
    return ans


if __name__ == "__main__":
    with open(sys.argv[1]) as f:
        code = json.load(f)
    ans = search(code, sys.argv[2], int(sys.argv[3]))
    print(json.dumps({"status": "EXCLUDED"} if ans is None else
                     {"status": "WITNESS", "weight": len(ans), "support": ans}))
