"""Code files, independent verification and the result store (compute side).

Code file (schema qedbench.code.v1)
-----------------------------------
{
  "schema": "qedbench.code.v1",
  "name":   "...",
  "n": 144, "hx": [[...], ...], "hz": [[...], ...],      # the CSS code itself
  "meta": {                                              # NEVER shown to the AI agent
    "family": "...", "construction": {...},
    "symmetry": {"cyclic_period": P, "generators": [...], "sector_exchange": [...], "lp_layout": {...}},
    "known": {"d": 12, "d_lower": 12, "d_upper": 12, "source": "..."},
    "witnesses": {"X": [[...]], "Z": [[...]]}
  }
}

Sector convention: a Z-type logical has zero syndrome on hx and is not in the
row space of hz; d_Z is the minimum weight of one.  d = min(d_X, d_Z).
"""
import hashlib
import json
import os
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "qedbench.code.v1"


def canonical_rows(rows):
    return [sorted(set(int(q) for q in row)) for row in rows]


def load_code(path):
    doc = json.loads(Path(path).read_text())
    doc["hx"], doc["hz"] = canonical_rows(doc["hx"]), canonical_rows(doc["hz"])
    doc.setdefault("meta", {})
    doc.setdefault("name", Path(path).stem)
    return doc


def save_code(doc, path):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    out = {"schema": SCHEMA, "name": doc.get("name", path.stem), "n": doc["n"],
           "hx": canonical_rows(doc["hx"]), "hz": canonical_rows(doc["hz"]), "meta": doc.get("meta", {})}
    path.write_text(json.dumps(out))
    return path


def check_code(doc):
    """Raise SystemExit with a readable message unless doc is a well-formed CSS code."""
    n = doc.get("n")
    if not isinstance(n, int) or n <= 0:
        raise SystemExit("the code needs a positive integer n (number of qubits)")
    for name in ("hx", "hz"):
        rows = doc.get(name)
        if not isinstance(rows, list) or not rows:
            raise SystemExit(f"{name} must be a non-empty list of rows")
        for row in rows:
            if any(not 0 <= q < n for q in row):
                raise SystemExit(f"{name} has a qubit index outside 0..{n - 1}")
    if not Verifier(doc).commutes():
        raise SystemExit("hx·hzᵀ ≠ 0 over GF(2): the two check matrices do not define a CSS code")


def public_view(doc):
    """What a solver with no side information receives: the matrices only."""
    return {"n": doc["n"], "hx": doc["hx"], "hz": doc["hz"]}


def fingerprint(doc):
    """Content hash of the CSS code (independent of name and metadata)."""
    blob = json.dumps(public_view(doc), sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(blob).hexdigest()[:16]


# ---------------------------------------------------------------------------
# independent GF(2) verification (deliberately separate from the AI toolbox)
# ---------------------------------------------------------------------------
def _word(indices):
    value = 0
    for q in indices:
        value ^= 1 << q
    return value


class _Echelon:
    def __init__(self, rows):
        self.pivots = {}
        for row in rows:
            row = self.reduce(row)
            if row:
                self.pivots[row.bit_length() - 1] = row

    def reduce(self, value):
        while value:
            pivot = self.pivots.get(value.bit_length() - 1)
            if pivot is None:
                return value
            value ^= pivot
        return 0


class Verifier:
    def __init__(self, doc):
        self.doc = doc
        self.n = doc["n"]
        self.words = {"x": [_word(r) for r in doc["hx"]], "z": [_word(r) for r in doc["hz"]]}
        self._echelons = {}

    def commutes(self):
        hz = self.words["z"]
        return all(((x & z).bit_count() & 1) == 0 for x in self.words["x"] for z in hz)

    def echelon(self, which):
        if which not in self._echelons:
            self._echelons[which] = _Echelon(self.words[which])
        return self._echelons[which]

    def parameters(self):
        rx, rz = len(self.echelon("x").pivots), len(self.echelon("z").pivots)
        return {"n": self.n, "k": self.n - rx - rz, "rank_hx": rx, "rank_hz": rz}

    def check_witness(self, sector, support):
        """Is `support` a nontrivial logical operator of this sector?"""
        if sector not in ("X", "Z"):
            return {"ok": False, "reason": "bad sector"}
        try:
            support = sorted(set(int(q) for q in support))
        except (TypeError, ValueError):
            return {"ok": False, "reason": "support is not a list of integers"}
        if not support or support[0] < 0 or support[-1] >= self.n:
            return {"ok": False, "reason": "empty or out-of-range support"}
        word = _word(support)
        checks = self.words["x" if sector == "Z" else "z"]
        if any((word & row).bit_count() & 1 for row in checks):
            return {"ok": False, "weight": len(support), "reason": "nonzero syndrome"}
        if self.echelon("z" if sector == "Z" else "x").reduce(word) == 0:
            return {"ok": False, "weight": len(support), "reason": "trivial: product of stabilizers"}
        return {"ok": True, "weight": len(support), "reason": "nontrivial logical operator"}


# ---------------------------------------------------------------------------
# result store
# ---------------------------------------------------------------------------
def append_record(record, path=None):
    path = Path(path or ROOT / "results" / "records.jsonl")
    path.parent.mkdir(parents=True, exist_ok=True)
    record.setdefault("recorded_utc", time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
    line = json.dumps(record) + "\n"
    fd = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
    try:
        os.write(fd, line.encode())
    finally:
        os.close(fd)
    return path


def read_records(path=None):
    path = Path(path or ROOT / "results" / "records.jsonl")
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def code_summary(doc, path=None):
    known = doc.get("meta", {}).get("known", {})
    return {"id": fingerprint(doc), "name": doc.get("name"), "n": doc["n"], "path": str(path) if path else None,
            "family": doc.get("meta", {}).get("family"), "known": known or None}
