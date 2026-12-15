"""Try one anchored bit and up to four others, filling the invertible companion block exactly."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def run(path, side, executable, work):
    c = json.loads(Path(path).read_text())
    size = c['n'] // 5
    assert size == 240
    rows = c['hx' if side == 'Z' else 'hz'][:size]
    block = 2 if side == 'Z' else 1
    # Reduce [companion | first block] to [I | systematic encoding map].
    matrix = [
        sum(1 << (q % size) for q in row if q // size == block)
        | (sum(1 << q for q in row if q < size) << size)
        for row in rows
    ]
    for i in range(size):
        j = next(k for k in range(i, size) if matrix[k] >> i & 1)
        matrix[i], matrix[j] = matrix[j], matrix[i]
        for k in range(size):
            if k != i and matrix[k] >> i & 1:
                matrix[k] ^= matrix[i]
    cols = [sum(((matrix[i] >> (size + q)) & 1) << i for i in range(size))
            for q in range(size)]
    table = work / 'columns'
    with table.open('w') as f:
        for col in cols:
            print(*(col >> (64*j) & (2**64-1) for j in range(4)), file=f)
    output = subprocess.check_output([executable, table, '5'], text=True)
    best = None
    for line in output.splitlines():
        selected = list(map(int, line.split()))
        parity = 0
        for q in selected:
            parity ^= cols[q]
        support = selected + [block*size+i for i in range(size) if parity >> i & 1]
        report = json.loads(subprocess.check_output(
            ['kit', 'verify', path, '--sector', side, '--support', ','.join(map(str, support))]))
        if report['nontrivial_logical']:
            best = dict(sector=side, weight=len(support), support=support)
    print(json.dumps(best))

if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        executable = work / 'pureupper'
        subprocess.run(['g++','-O3','-march=native','-std=c++17',
                        str(Path(__file__).with_name('pureupper.cpp')),'-o',executable], check=True)
        for side in ('Z','X'):
            run(sys.argv[1], side, executable, work)
