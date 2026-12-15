"""Analysis utilities shared by the qd toolbox and the agent kit: exact GF(2) facts,
witness checks, symmetry detection and quotient codes.  No distance solver lives here.
"""
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from . import gf2

HERE = Path(__file__).resolve().parent.parent
BIN = HERE / "bin"
SECTORS = ("X", "Z")


def default_threads():
    return int(os.environ.get("QD_THREADS", "8"))


def emit(value):
    print(json.dumps(value))


def cache_dir():
    path = Path(os.environ.get("TMPDIR", tempfile.gettempdir())) / "qd_cache"
    path.mkdir(parents=True, exist_ok=True)
    return path


# ---------------------------------------------------------------------------
# native back end
# ---------------------------------------------------------------------------
def native_input(code, sector, perms=(), extra_checks=None):
    """Write (once) the sector problem file read by the native tools.

    `extra_checks` are additional rows from the row space of the checks (they change
    the search effort, never the code)."""
    checks, stabs = code.checks(sector), code.stabilizers(sector)
    if extra_checks:
        checks = checks + list(extra_checks)
    lines = [f"{code.n} {len(checks)} {len(stabs)} {len(perms)}"]
    lines += [" ".join(map(str, [len(row), *row])) for row in checks]
    lines += [" ".join(map(str, [len(row), *row])) for row in stabs]
    lines += [" ".join(map(str, perm)) for perm in perms]
    text = "\n".join(lines) + "\n"
    digest = hashlib.sha256(text.encode()).hexdigest()[:24]
    path = cache_dir() / f"{digest}.{sector}.txt"
    if not path.exists():
        path.write_text(text)
    if perms or extra_checks:  # same row spaces: share the cached logical tests with the plain file
        plain = native_input(code, sector)
        tests, mine = Path(str(plain) + ".tests"), Path(str(path) + ".tests")
        if tests.exists() and not mine.exists():
            try:
                os.link(tests, mine)
            except OSError:
                pass
    return path


def run_native(argv, timeout=None):
    proc = subprocess.run([str(a) for a in argv], capture_output=True, text=True, timeout=timeout)
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(f"{Path(str(argv[0])).name} failed: {proc.stderr.strip()[:500]}")
    return json.loads(proc.stdout)


def linear_facts(code):
    """Ranks, k and even-weight flags (exact, native)."""
    if "lin" not in code._cache:
        out = run_native([BIN / "qd_lin", native_input(code, "Z")])
        code._cache["lin"] = {"rank_hx": out["rank_checks"], "rank_hz": out["rank_stabilizers"], "k": out["k"],
                              "commutes": out["commute"],
                              "even_only": {"Z": out["checks_even_only"], "X": out["stabilizers_even_only"]}}
    return code._cache["lin"]


def verify_supports(code, sector, supports):
    path = cache_dir() / f"verify.{os.getpid()}.txt"
    path.write_text("".join(" ".join(map(str, [len(s), *s])) + "\n" for s in supports))
    try:
        return run_native([BIN / "qd_lin", native_input(code, sector), "--verify", path])["verify"]
    finally:
        path.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# symmetry
# ---------------------------------------------------------------------------
def permute_rows(rows, perm):
    return [tuple(sorted(perm[j] for j in row)) for row in rows]


def row_map(rows, perm):
    """Induced permutation on rows when the permutation maps rows to rows, else None."""
    index = {tuple(row): i for i, row in enumerate(rows)}
    images = [index.get(row) for row in permute_rows(rows, perm)]
    return None if None in images or len(set(images)) != len(rows) else images


def in_span(rows_int, vectors):
    echelon = gf2.Echelon(rows_int)
    return all(gf2.from_support(v) in echelon for v in vectors)


def preserves(code, perm):
    """Does this qubit permutation preserve both check row spaces?"""
    for which in ("x", "z"):
        rows = code.hx if which == "x" else code.hz
        if row_map(rows, perm) is None and not in_span(code.ints(which), permute_rows(rows, perm)):
            return False
    return True


def exchanges(code, perm):
    """Does this qubit permutation swap the X and Z check row spaces?"""
    moved_x, moved_z = permute_rows(code.hx, perm), permute_rows(code.hz, perm)
    if set(moved_x) == {tuple(r) for r in code.hz} and set(moved_z) == {tuple(r) for r in code.hx}:
        return True
    facts = linear_facts(code)
    return (facts["rank_hx"] == facts["rank_hz"] and in_span(code.ints("z"), moved_x)
            and in_span(code.ints("x"), moved_z))


def find_symmetries(code, want_exchange=True):
    """Automorphisms of the coloured Tanner graph (igraph/BLISS).

    Returns (generators, exchange): qubit permutations preserving both check
    spaces, and optionally one permutation swapping them.  Only automorphisms of
    the given generator sets are found — a subgroup of the code's full group.
    """
    import igraph

    n, mx, mz = code.n, len(code.hx), len(code.hz)
    edges = [(q, n + i) for i, row in enumerate(code.hx) for q in row]
    edges += [(q, n + mx + i) for i, row in enumerate(code.hz) for q in row]
    graph = igraph.Graph(n=n + mx + mz, edges=edges)
    colors = [0] * n + [1] * mx + [2] * mz
    identity = list(range(n))
    generators = [g[:n] for g in graph.automorphism_group(color=colors)]
    generators = [g for g in generators if g != identity and preserves(code, g)]
    exchange = None
    if want_exchange and mx == mz:
        merged = [0] * n + [1] * (mx + mz)
        for g in graph.automorphism_group(color=merged):
            if all(g[n + i] >= n + mx for i in range(mx)) and exchanges(code, g[:n]):
                exchange = g[:n]
                break
    return generators, exchange


def orbits_of(n, perms):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for perm in perms:
        for q in range(n):
            a, b = find(q), find(perm[q])
            if a != b:
                parent[max(a, b)] = min(a, b)
    groups = {}
    for q in range(n):
        groups.setdefault(find(q), []).append(q)
    return [groups[r] for r in sorted(groups)]


def load_symmetry(code, path):
    if not path:
        return {"generators": [], "exchange": None}
    doc = json.loads(Path(path).read_text())
    if isinstance(doc, list):
        doc = {"generators": doc, "exchange": None}
    for perm in doc["generators"]:
        if sorted(perm) != list(range(code.n)) or not preserves(code, perm):
            raise SystemExit("a supplied permutation does not preserve both check spaces; refusing to use it")
    return doc


def compose_power(perm, power):
    """perm applied `power` times."""
    n = len(perm)
    result, base = list(range(n)), list(perm)
    while power:
        if power & 1:
            result = [base[x] for x in result]
        base = [base[x] for x in base]
        power >>= 1
    return result


def order_of(perm):
    current, order = list(perm), 1
    identity = list(range(len(perm)))
    while current != identity:
        current = [perm[x] for x in current]
        order += 1
        if order > 10 ** 6:
            return None
    return order


# ---------------------------------------------------------------------------
# quotient codes (operators invariant under a subgroup of symmetries)
# ---------------------------------------------------------------------------
def quotient_code(code, perms):
    """Fold the code by the group generated by `perms`.

    Qubits become orbits; a check orbit touches a qubit orbit when a
    representative check meets it an odd number of times.  For any undetectable
    operator of the quotient, the union of its orbits ("pullback") is an
    undetectable operator of the original code.
    """
    orbits = orbits_of(code.n, perms)
    where = {}
    for index, orbit in enumerate(orbits):
        for q in orbit:
            where[q] = index

    def fold(rows):
        seen, folded = set(), []
        for row in rows:
            counts = {}
            for q in row:
                counts[where[q]] = counts.get(where[q], 0) ^ 1
            image = tuple(sorted(o for o, parity in counts.items() if parity))
            if image and image not in seen:
                seen.add(image)
                folded.append(list(image))
        return folded

    return {"n": len(orbits), "hx": fold(code.hx), "hz": fold(code.hz), "orbits": orbits}


# ---------------------------------------------------------------------------
# building blocks
# ---------------------------------------------------------------------------
def info(code):
    def weights(rows, n):
        col = [0] * n
        for row in rows:
            for q in row:
                col[q] += 1
        lens = [len(r) for r in rows] or [0]
        return {"rows": len(rows), "row_weight_min": min(lens), "row_weight_max": max(lens),
                "col_weight_min": min(col), "col_weight_max": max(col)}

    parent = list(range(code.n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for row in code.hx + code.hz:
        for q in row[1:]:
            a, b = find(row[0]), find(q)
            if a != b:
                parent[a] = b
    components = sum(1 for q in range(code.n) if find(q) == q)
    facts = linear_facts(code)
    return {"n": code.n, "k": facts["k"], "rank_hx": facts["rank_hx"], "rank_hz": facts["rank_hz"],
            "css_commutes": facts["commutes"], "hx": weights(code.hx, code.n), "hz": weights(code.hz, code.n),
            "tanner_components": components, "even_weight_only": facts["even_only"],
            "code_id": code.fingerprint(),
            "note": "sector Z = Z-type logicals (kernel of hx modulo rows of hz); sector X is the reverse"}


def parse_support(text):
    if text.startswith("@"):
        return [int(q) for q in json.loads(Path(text[1:]).read_text())]
    return [int(t) for t in text.replace(" ", ",").split(",") if t.strip()]
