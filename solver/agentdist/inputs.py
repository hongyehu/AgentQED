"""Reading check matrices into the solver's code format (standard library only).

The solver works on a code file  {"schema": ..., "name": ..., "n": n, "hx": [...], "hz": [...], "meta": {...}}
whose rows list the zero-based qubits of each stabilizer generator.  This module builds one from

* a code file of that form (``.json`` with keys n, hx, hz);
* two check-matrix files, one for H_X and one for H_Z, in any of these formats:
    ``.mtx``              MatrixMarket coordinate format (1-based; entries are taken mod 2)
    ``.alist``            alist format (MacKay)
    ``.npy``              NumPy array, dense 0/1 (bool or integer)
    ``.json``             dense 0/1 matrix as a list of rows
    anything else         dense 0/1 text: one row per line, entries separated by spaces or commas,
                          or written together ("0110..."); lines starting with '#' are ignored
* Python objects (``code_from_matrices``): lists of 0/1 rows, NumPy arrays, SciPy sparse matrices,
  or lists of supports.
"""
import ast
import json
import re
import struct
from pathlib import Path

SCHEMA = "qedbench.code.v1"


# ---------------------------------------------------------------------------
# matrices -> rows of supports
# ---------------------------------------------------------------------------
def _dense_rows(matrix):
    rows, width = [], None
    for index, row in enumerate(matrix):
        row = [int(value) for value in row]
        if width is None:
            width = len(row)
        elif len(row) != width:
            raise ValueError(f"row {index} has {len(row)} entries, the first row has {width}")
        rows.append([q for q, value in enumerate(row) if value % 2])
    return rows, width


def rows_from_object(matrix, supports=False, n=None):
    """Rows of supports and the number of columns, from a dense matrix, a SciPy sparse matrix or supports."""
    if supports:
        rows = [sorted({int(q) for q in row}) for row in matrix]
        width = n if n is not None else 1 + max((q for row in rows for q in row), default=-1)
        return rows, width
    if hasattr(matrix, "tocoo"):  # SciPy sparse
        coo = matrix.tocoo()
        rows = [set() for _ in range(coo.shape[0])]
        for i, j, value in zip(coo.row.tolist(), coo.col.tolist(), coo.data.tolist()):
            if int(value) % 2:
                rows[i] ^= {j}
        return [sorted(row) for row in rows], coo.shape[1]
    if hasattr(matrix, "tolist"):  # NumPy array
        matrix = matrix.tolist()
    return _dense_rows(matrix)


def read_mtx(path):
    rows, shape = {}, None
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("%"):
            continue
        parts = line.split()
        if shape is None:
            shape = (int(parts[0]), int(parts[1]))
            continue
        i, j = int(parts[0]) - 1, int(parts[1]) - 1
        if len(parts) < 3 or int(float(parts[2])) % 2:
            rows.setdefault(i, set()).symmetric_difference_update({j})
    if shape is None:
        raise ValueError(f"{path}: no MatrixMarket size line")
    return [sorted(rows.get(i, ())) for i in range(shape[0])], shape[1]


def read_alist(path):
    numbers = [line.split() for line in Path(path).read_text().splitlines() if line.strip()]
    columns, rows = int(numbers[0][0]), int(numbers[0][1])
    body = numbers[4:]
    if len(body) < columns + rows:
        raise ValueError(f"{path}: expected {columns} column lines and {rows} row lines after the header")
    row_lines = body[columns:columns + rows]
    return [sorted({int(x) - 1 for x in line if int(x) > 0}) for line in row_lines], columns


_NPY_TYPES = {"b1": "?", "u1": "B", "i1": "b", "u2": "H", "i2": "h", "u4": "I", "i4": "i", "u8": "Q", "i8": "q",
              "f4": "f", "f8": "d"}


def read_npy(path):
    data = Path(path).read_bytes()
    if data[:6] != b"\x93NUMPY":
        raise ValueError(f"{path}: not a .npy file")
    major = data[6]
    header_len = struct.unpack("<H", data[8:10])[0] if major == 1 else struct.unpack("<I", data[8:12])[0]
    start = 10 if major == 1 else 12
    header = ast.literal_eval(data[start:start + header_len].decode("latin1"))
    descr, shape, fortran = header["descr"], header["shape"], header["fortran_order"]
    if len(shape) != 2:
        raise ValueError(f"{path}: expected a 2-D array, got shape {shape}")
    order, kind = descr[0], descr[1:]
    if kind not in _NPY_TYPES:
        raise ValueError(f"{path}: unsupported dtype {descr} (use bool or integers)")
    endian = ">" if order == ">" else "<"
    count = shape[0] * shape[1]
    values = struct.unpack_from(f"{endian}{count}{_NPY_TYPES[kind]}", data, start + header_len)
    m, n = shape
    get = (lambda i, j: values[j * m + i]) if fortran else (lambda i, j: values[i * n + j])
    return [[j for j in range(n) if int(get(i, j)) % 2] for i in range(m)], n


def read_dense_text(path):
    matrix = []
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        tokens = [token for token in re.split(r"[\s,;]+", line) if token]
        if len(tokens) == 1 and len(tokens[0]) > 1:
            tokens = list(tokens[0])  # "0110..."
        if any(token not in ("0", "1") for token in tokens):
            raise ValueError(f"{path}: expected a dense 0/1 matrix, found {line[:60]!r}")
        matrix.append(tokens)
    return _dense_rows(matrix)


def read_matrix(path):
    """Rows of supports and the number of columns of one check-matrix file."""
    path = Path(path)
    suffix = path.suffix.lower()
    if suffix == ".mtx":
        return read_mtx(path)
    if suffix == ".alist":
        return read_alist(path)
    if suffix == ".npy":
        return read_npy(path)
    if suffix == ".json":
        return _dense_rows(json.loads(path.read_text()))
    return read_dense_text(path)


# ---------------------------------------------------------------------------
# codes
# ---------------------------------------------------------------------------
def published_meta(lower=None, upper=None, operators=None, note=None):
    """The block of known bounds that is handed to the agent (as published.json), as in the paper's runs."""
    if lower is None and upper is None and not operators:
        return None
    block = {"d_lower": lower, "d_upper": upper,
             "lower_basis": "stated by the user of this solver; not re-verified" if lower is not None else None,
             "upper_basis": "stated by the user of this solver; not re-verified" if upper is not None else None,
             "operators": {sector.upper(): sorted(int(q) for q in support) for sector, support in (operators or {}).items()}}
    if note:
        block["note"] = note
    return block


def make_code(hx_rows, hz_rows, n, name="code", published=None):
    if any(q >= n or q < 0 for row in hx_rows + hz_rows for q in row):
        raise ValueError("a qubit index is outside 0..n-1")
    meta = {}
    if published:
        meta["published"] = published
    return {"schema": SCHEMA, "name": name, "n": n, "hx": hx_rows, "hz": hz_rows, "meta": meta}


def code_from_matrices(hx, hz, name="code", supports=False, n=None, published=None):
    """A code document from two matrices (see the module docstring for what is accepted)."""
    hx_rows, nx = rows_from_object(hx, supports, n)
    hz_rows, nz = rows_from_object(hz, supports, n)
    if not supports and nx != nz:
        raise ValueError(f"H_X has {nx} columns and H_Z has {nz}: they must act on the same qubits")
    return make_code(hx_rows, hz_rows, n or max(nx, nz), name, published)


def code_from_files(hx_path, hz_path, name=None, published=None):
    hx_rows, nx = read_matrix(hx_path)
    hz_rows, nz = read_matrix(hz_path)
    if nx != nz:
        raise ValueError(f"{hx_path} has {nx} columns and {hz_path} has {nz}: they must act on the same qubits")
    return make_code(hx_rows, hz_rows, nx, name or Path(hx_path).parent.name or "code", published)


def load_code_file(path):
    doc = json.loads(Path(path).read_text())
    if not isinstance(doc, dict) or not {"n", "hx", "hz"} <= set(doc):
        raise ValueError(f"{path}: a code file needs the keys n, hx, hz (rows as lists of qubit indices); "
                         f"for check-matrix files use --hx and --hz")
    doc.setdefault("schema", SCHEMA)
    doc.setdefault("name", Path(path).stem)
    doc.setdefault("meta", {})
    return doc


def commutes(doc):
    """hx·hzᵀ = 0 over GF(2) (a quick check on the driver side, for small and medium codes)."""
    columns = {}
    for index, row in enumerate(doc["hz"]):
        for q in row:
            columns[q] = columns.get(q, 0) ^ (1 << index)
    for row in doc["hx"]:
        acc = 0
        for q in row:
            acc ^= columns.get(q, 0)
        if acc:
            return False
    return True


def write_code(doc, path):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc))
    return path
