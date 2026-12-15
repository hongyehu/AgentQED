"""CSS code container used by the qd toolbox.

Conventions
-----------
hx, hz : lists of rows, each row a list of zero-based qubit indices.
Sector "Z": Z-type logical operators.  A support z is undetectable when
            H_X z = 0 and nontrivial when z is not in rowspace(H_Z).
Sector "X": the same with H_X and H_Z exchanged.
d_Z, d_X are the minimum weights of nontrivial operators; d = min(d_X, d_Z).
"""
import hashlib
import json
from pathlib import Path

from . import gf2


class CSS:
    def __init__(self, n, hx, hz):
        self.n = int(n)
        self.hx = [sorted(set(int(j) for j in row)) for row in hx]
        self.hz = [sorted(set(int(j) for j in row)) for row in hz]
        for row in self.hx + self.hz:
            if row and not (0 <= row[0] and row[-1] < self.n):
                raise ValueError("qubit index out of range")
        self._cache = {}

    @classmethod
    def load(cls, path):
        doc = json.loads(Path(path).read_text())
        return cls(doc["n"], doc["hx"], doc["hz"])

    def fingerprint(self):
        """Content hash of (n, hx, hz); printed by the tools so results can be tied to a code."""
        blob = json.dumps({"n": self.n, "hx": self.hx, "hz": self.hz}, sort_keys=True, separators=(",", ":"))
        return hashlib.sha256(blob.encode()).hexdigest()[:16]

    # -- sector views -----------------------------------------------------
    def checks(self, sector):
        """Rows that an operator of this sector must commute with."""
        return self.hx if sector == "Z" else self.hz

    def stabilizers(self, sector):
        """Rows generating the trivial operators of this sector."""
        return self.hz if sector == "Z" else self.hx

    def ints(self, which):
        key = ("ints", which)
        if key not in self._cache:
            rows = self.hx if which == "x" else self.hz
            self._cache[key] = [gf2.from_support(row) for row in rows]
        return self._cache[key]

    def check_ints(self, sector):
        return self.ints("x" if sector == "Z" else "z")

    def stab_ints(self, sector):
        return self.ints("z" if sector == "Z" else "x")

    # -- parameters -------------------------------------------------------
    def commutes(self):
        hz = self.ints("z")
        return all(not gf2.dot(x, z) for x in self.ints("x") for z in hz)

    def ranks(self):
        if "ranks" not in self._cache:
            self._cache["ranks"] = (gf2.rank(self.ints("x")), gf2.rank(self.ints("z")))
        return self._cache["ranks"]

    @property
    def k(self):
        rx, rz = self.ranks()
        return self.n - rx - rz

    def logical_tests(self, sector):
        """k rows L with: for z in ker(checks), z is nontrivial  <=>  L z != 0.

        These are representatives of the opposite-type logical operators:
        a basis of ker(stabilizers) modulo rowspace(checks).
        """
        key = ("tests", sector)
        if key not in self._cache:
            opposite_kernel = gf2.kernel(self.stab_ints(sector), self.n)
            self._cache[key] = gf2.complement_basis(opposite_kernel, self.check_ints(sector))
        return self._cache[key]

    def is_logical(self, sector, support_indices):
        """(ok, reason): zero syndrome and outside the stabilizer row space."""
        word = gf2.from_support(support_indices)
        if word == 0:
            return False, "empty support"
        if any(gf2.dot(word, row) for row in self.check_ints(sector)):
            return False, "nonzero syndrome"
        key = ("echelon", sector)
        if key not in self._cache:
            self._cache[key] = gf2.Echelon(self.stab_ints(sector))
        if word in self._cache[key]:
            return False, "trivial (a product of stabilizers)"
        return True, "nontrivial logical operator"

    def even_only(self, sector):
        """True when every undetectable operator of this sector has even weight
        (the all-ones vector lies in the row space of the checks)."""
        return ((1 << self.n) - 1) in gf2.Echelon(self.check_ints(sector))
