# Affine-coset circulant lift, circulant size 32 — settled at d = 32

Reconstructed by the harness from the run's own files, its method statement and later measurements
(the run predates the library). The programs in `tools/` are exactly what that agent wrote.

## Recognise it by
- n = 16384 = 512 x 32; 6144 X-checks and 6144 Z-checks, all of weight 8; every qubit in 3 X-checks and 3 Z-checks.
- On each side the checks split into 3 classes of pairwise disjoint checks, each class covering every qubit once.
- An X-check and a Z-check share 0 or 2 qubits. Every undetectable operator has even weight.
- One symmetry generator, of order 32: qubit q = 32*v + t goes to 32*v + (t+1 mod 32) ("fibre shift", 512 fibres).
  Rows come in blocks of 32 consecutive shifts of one row.
- The base index v has 9 bits = three 3-bit coordinates, i.e. a point of an 8x8x8 grid. For the Z sector (checks hx)
  the coordinates are (v&7, (v>>3)&7, v>>6); for the X sector (checks hz) the 3x3 bit matrix is transposed first.
  A check holds the 8 base points of one axis-parallel grid line, each with its own fibre offset.
- Other members of the family have circulant size L = n/512 instead of 32, with the same grid and ordering.

## What worked
- Upper bound: two values per coordinate give a 2x2x2 box of 8 base points. Follow the fibre offsets around the box;
  if the holonomies have gcd g with 32, the lift closes on 8*32/g qubits. Lightest nontrivial box: weight 32.
- Reformulation for the lower bound: fix one coordinate (8 "slices"). Inside a slice every qubit lies in exactly one
  check of each of the two other classes, so a slice is a bipartite graph (256 + 256 vertices = checks, 2048 edges =
  qubits, degree 8) and a zero-syndrome support restricted to a slice is an edge-disjoint union of simple cycles.
  The third class only pairs equal positions across slices: each position must be used an even number of times.
- Case split: (a) exactly two occupied slices: the support is W/2 positions used in both slices; search over those
  with parity counters (`DoubleLayer`). (b) three or more: some slice holds a cycle of length k <= W/3; root at such a
  shortest cycle (fibre shift fixes t = 0, base positions ordered), then repeatedly take an unpaired position and
  close a cycle through it in another slice (`Cycles`, `Path`).
- Pruning, each provable: (1) every unpaired position needs one more qubit, so #unpaired <= remaining; (2) an edge on
  a so far unused position costs two (itself and its partner); (3) exact BFS distance tables per slice: a path that
  cannot return to its target within the remaining length is cut, and in the weighted version already-unpaired
  positions are free edges (`calc`); (4) when slack is small, unpaired positions that cannot share a cycle vertex
  with another unpaired one in any free slice each cost extra (`lostU`, `lostV`); (5) a minimum-weight logical meets
  a stabilizer row in at most 4 of its 8 qubits; (6) later cycles are no shorter than the root cycle; (7) if the
  remaining unpaired positions form an even subgraph in one unused slice, the completion is forced.
- Nontriviality by bitset row reduction against an echelon basis of the stabilizer rows. OpenMP over root positions.

## What did not work
- Random information-set decoding for the upper bound: at this size it only finds weights near 2000.

## How to run the tools
    cp library/entries/0001_kasai-P32-paper/tools/* .     # next to code.json
    python3 geometry.py                                   # box upper bounds, both sectors; writes answer.json
    python3 prep.py                                       # writes gridX, gridZ (slice graphs + stabilizer rows)
    g++ -O3 -march=native -std=c++17 -fopenmp fast.cpp -o fast
    OMP_NUM_THREADS=48 ./fast Z 30 3                      # sector, cutoff, mode: 1 two-slice case, 2 cycle case, 3 both
Last line `EXCLUDED Z 30 ALL` or `WITNESS Z 30 ALL` (support in `hitZ`). Mode 3 is the complete search.
`update.py W` folds the results into answer.json. `search.cpp` + `faster.py` show how `fast.cpp` was derived.

## Limits
- Hard-coded for circulant size 32 and this qubit ordering: N=16384, P=2048 positions per slice, V=512 vertices,
  6144 stabilizer rows, and literals 32 / 256 / 1024 in the index arithmetic of fast.cpp, 32 in geometry.py and
  prep.py. For circulant size L: N=512L, P=64L, V=16L, 8L per block, 192L rows.
- Fixed file names and row counts: it is not a `certify.sh`. A planted control (stabilizer rows missing) needs the
  row count in prep.py and fast.cpp made variable.
- Path buffers (F=64) cap the cutoff near 60.
- Verdicts were confirmed independently on this one code only: run planted controls on any new instance.
