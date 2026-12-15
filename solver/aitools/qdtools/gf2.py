"""GF(2) linear algebra on Python integers used as bit vectors (bit j = coordinate j)."""


def from_support(indices):
    value = 0
    for j in indices:
        value ^= 1 << j
    return value


def support(value):
    out = []
    while value:
        low = value & -value
        out.append(low.bit_length() - 1)
        value ^= low
    return out


class Echelon:
    """Incremental row-echelon basis keyed by leading bit."""

    def __init__(self, rows=()):
        self.pivots = {}
        for row in rows:
            self.add(row)

    def reduce(self, value):
        pivots = self.pivots
        while value:
            lead = value.bit_length() - 1
            pivot = pivots.get(lead)
            if pivot is None:
                return value
            value ^= pivot
        return 0

    def add(self, value):
        value = self.reduce(value)
        if value:
            self.pivots[value.bit_length() - 1] = value
            return True
        return False

    def __contains__(self, value):
        return self.reduce(value) == 0

    @property
    def rank(self):
        return len(self.pivots)


def rank(rows):
    return Echelon(rows).rank


def kernel(rows, n):
    """Basis of {z : row . z = 0 for every row}, as integers over n coordinates."""
    m = len(rows)
    # Column j of the matrix, tagged with the unit vector e_j in the high bits.
    columns = [0] * n
    for i, row in enumerate(rows):
        while row:
            low = row & -row
            columns[low.bit_length() - 1] |= 1 << i
            row ^= low
    pivots = {}
    basis = []
    mask = (1 << m) - 1
    for j in range(n):
        value = columns[j] | (1 << (m + j))
        while value & mask:
            lead = (value & mask).bit_length() - 1
            pivot = pivots.get(lead)
            if pivot is None:
                pivots[lead] = value
                break
            value ^= pivot
        else:
            basis.append(value >> m)
    return basis


def complement_basis(space_rows, sub_rows):
    """Vectors of span(space_rows) that extend span(sub_rows) to the whole span."""
    echelon = Echelon(sub_rows)
    return [row for row in space_rows if echelon.add(row)]


def dot(a, b):
    return (a & b).bit_count() & 1
