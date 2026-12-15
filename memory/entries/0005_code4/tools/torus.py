"""Distance certificate for square faces of a periodic four-dimensional grid."""
import itertools
import json
import math
import sys
import time


AXES = range(4)
PAIRS = tuple(itertools.combinations(AXES, 2))
TRIPLES = tuple(itertools.combinations(AXES, 3))
PAIR_INDEX = {p: i for i, p in enumerate(PAIRS)}


def bits(row):
    return sum(1 << q for q in row)


def reduce_by(v, basis):
    while v:
        p = v.bit_length() - 1
        if p not in basis:
            break
        v ^= basis[p]
    return v


def echelon(rows):
    basis = {}
    for row in rows:
        v = reduce_by(row, basis)
        if v:
            basis[v.bit_length() - 1] = v
    return basis


def require(condition, message):
    if not condition:
        raise ValueError(message)


def solve(code, sector, cutoff):
    start = time.perf_counter()
    n = code["n"]
    L = math.isqrt(math.isqrt(n // 6))
    require(L >= 3 and 6 * L**4 == n, "expected six face types on a four-torus")
    stride = [L**a for a in AXES]
    coords = [tuple(v // s % L for s in stride) for v in range(L**4)]
    edge_rows, cube_rows = set(), set()
    dual = []
    opposite = [PAIR_INDEX[tuple(a for a in AXES if a not in pair)] for pair in PAIRS]
    for v, x in enumerate(coords):
        plus = [v + s * (1 if x[a] < L-1 else 1-L) for a, s in enumerate(stride)]
        minus = [v + s * (-1 if x[a] else L-1) for a, s in enumerate(stride)]
        neg = sum((-x[a] % L) * stride[a] for a in AXES)
        dual.extend(6 * neg + p for p in opposite)
        for i in AXES:
            faces = []
            for j in AXES:
                if i != j:
                    p = PAIR_INDEX[tuple(sorted((i, j)))]
                    faces.extend((6*v + p, 6*minus[j] + p))
            edge_rows.add(tuple(sorted(faces)))
        for triple in TRIPLES:
            faces = []
            for a in triple:
                p = PAIR_INDEX[tuple(b for b in triple if b != a)]
                faces.extend((6*v + p, 6*plus[a] + p))
            cube_rows.add(tuple(sorted(faces)))

    if sector == "Z":
        checks = {tuple(sorted(row)) for row in code["hx"]}
        stabs = {tuple(sorted(row)) for row in code["hz"]}
    else:
        # Duality identifies X supports with ordinary closed two-chains.
        checks = {tuple(sorted(dual[q] for q in row)) for row in code["hz"]}
        stabs = {tuple(sorted(dual[q] for q in row)) for row in code["hx"]}
    require(checks == edge_rows and stabs <= cube_rows,
            "input must have the full syndrome side and a subset of cubical stabilizers")

    edge_bits = [bits(row) for row in sorted(checks)]
    cube_bits = [bits(row) for row in sorted(cube_rows)]
    edge_basis = echelon(edge_bits)
    cube_basis = echelon(cube_bits)
    require(n - len(edge_basis) - len(cube_basis) == len(PAIRS),
            "the full quotient must have dimension six")

    planes, detectors = [], []
    for p, (a, b) in enumerate(PAIRS):
        # Project a closed support onto the (a,b) coordinate torus.
        slices = [[] for _ in range(L*L)]
        plane = []
        other = [j for j in AXES if j not in (a, b)]
        for v, x in enumerate(coords):
            q = 6*v + p
            slices[x[a] + L*x[b]].append(q)
            if x[other[0]] == x[other[1]] == 0:
                plane.append(q)
        detector = bits(slices[0])
        plane_bits = bits(plane)
        require(all((row & detector).bit_count() % 2 == 0 for row in cube_bits),
                "slice parity must vanish on every full boundary")
        require(all((row & plane_bits).bit_count() % 2 == 0 for row in edge_bits),
                "coordinate plane must have zero syndrome")
        # Differences in the check span imply equal parities on all closed supports.
        require(all(reduce_by(bits(s) ^ detector, edge_basis) == 0 for s in slices[1:]),
                "parallel slices are not equivalent")
        require(len(plane) == L*L, "wrong plane size")
        planes.append(plane)
        detectors.append(detector)
    # Identity pairing and dimension six imply that these detect ALL full-code logicals.
    require(all((bits(plane) & det).bit_count() % 2 == (i == j)
                for i, plane in enumerate(planes) for j, det in enumerate(detectors)),
            "plane/slice pairing must be the identity")

    witness = None
    missing_tested = 0
    if cutoff >= 6 and stabs != cube_rows:
        actual_basis = echelon(bits(row) for row in sorted(stabs))
        for row in sorted(cube_rows - stabs):
            missing_tested += 1
            # A strict subspace omits at least one generator of the full space.
            if reduce_by(bits(row), actual_basis):
                witness = list(row)
                break
    # Below area L^2, a closed support is a full boundary: nonzero slice parity costs L^2 distinct faces.
    # Full boundaries are even (cubes have size six); a face needs four distinct neighbours to close its four edges.
    # Thus no nonempty closed support has weight below six, even when the stabilizer span shrinks.
    if witness is None and cutoff >= L*L:
        witness = planes[0]
    if witness is not None and sector == "X":
        witness = sorted(dual[q] for q in witness)
    print(f"ranks={len(edge_basis)},{len(cube_basis)} full "
          f"projection_slices={len(PAIRS)*L*L} missing_rows_tested={missing_tested} "
          f"seconds={time.perf_counter()-start:.6f} cores=1", file=sys.stderr)
    return witness


if __name__ == "__main__":
    path, sector, weight = sys.argv[1:]
    require(sector in ("X", "Z"), "sector must be X or Z")
    with open(path) as source:
        witness = solve(json.load(source), sector, int(weight))
    result = {"status": "EXCLUDED"} if witness is None else {
        "status": "WITNESS", "weight": len(witness), "support": witness}
    print(json.dumps(result))
