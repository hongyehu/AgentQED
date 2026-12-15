## Recognise it by
- n = 16384 = 512 times 32. Each side has 6144 weight-8 checks, three per qubit. Three disjoint covering classes on each side. Same-side overlaps at most one, cross-side zero or two.
- q = L*v + t, L = 32. A common cyclic shift of t preserves both matrices. Read v in three 3-bit coordinates for hx, and transpose the 3-by-3 digit matrix for hz. Syndrome rows run along axis-parallel lines in an 8-by-8-by-8 grid.
- This input has ranks 6121/6121 and Tanner 8-cycle counts 54272/53120 (hx/hz). Search both sectors.

## What worked
- Certified d = d_X = 32. Both sectors excluded through 30, parity excludes 31. In X coordinates the pairs (0,2), (3,7), (1,5) give a box with four fibre copies per corner. The Z box search supplied a verified upper bound of 64.
- Started with 0001_kasai-P32-paper's geometry.py and fast.cpp. Reconstructed offsets from each input, independent of row order, supported variable stabilizer row counts, checked the actual surviving shift, and made each invocation build its own grid.
- Lift a box on two values per coordinate. Offsets specify transports; the subgroup of cyclic discrepancies around faces determines the number of copies. Test each new smallest candidate against the actual stabilizer span.
- Fix the first coordinate. Each slice is bipartite, with qubits as edges. Each restricted kernel support decomposes into simple cycles. Every position in the first-direction class occurs evenly across slices.
- Two occupied slices must use identical positions. Add a pair at a time, branch at an odd vertex and partition siblings by the first chosen option. Each pair cancels at most one odd check per vertex class.
- With three or more slices, choose a shortest cycle in an edge-disjoint decomposition. Its length k is at most W/3. Each later cycle has length at least k, and can be ordered through an unpaired position until the support closes.
- Stop at any nonempty closed subset. A minimum logical cannot contain a proper kernel support: either the subset or its complement would be a lighter logical.
- An odd position needs one more edge. Using an even position on the next simple cycle consumes two units of remaining slack including its later partner. No slice can contain more than half the support.
- Return-path BFS distances and relaxed distances with unpaired edges free give lower bounds. An isolated mandatory endpoint needs a distinct extra edge. Count endpoints on each side separately.
- A last residual slice is uniquely specified by the currently unpaired positions. Directly test its vertex parity. Intersecting a weight-8 stabilizer more than four times would allow a lighter logical.
- OpenMP distributes roots. A fibre shift fixes the least position's residue only to the extent verified on actual stabilizer rows. Candidates are reduced by a packed binary echelon basis.

## Measured
- From 24 to 26, 26 to 28, and 28 to 30, node growth was approximately 10.6x, 3.9x and 12.1x per two additional qubits.
- Both planted controls returned weight 8 and passed kit verify. The independent unsymmetrized generic search matched all eight verdicts at cutoffs 6 and 8 on the two sectors and controls. Direct slice search at cutoff 32 recovered the X box.

## What did not work
- Guessing this instance's distance from the earlier case would miss changes in its offsets. Here the lightest lifted Z box has weight 64 and the X side supplies a verified box of weight 32.

## How to run the tools
- `bash certify.sh code.json X 24` or `bash certify.sh code.json Z 24`. The final stdout line is JSON. Set QD_THREADS to the core count.
- `python3 geometry.py` next to code.json searches box lifts at the input lift size and writes an initial answer.json.

- Independent check: `kit export code.json --sector X -o X.txt`, `g++ -O3 -march=native -std=c++17 -fopenmp -pthread generic.cpp -o generic`, then `OMP_NUM_THREADS=48 ./generic X.txt 8`.

## Limits
- The search expects a full three-axis grid on the syndrome side and up to three incident weight-8 stabilizers per qubit. Deleted stabilizer rows are allowed. The box script expects consecutive blocks of L shifts in standard qubit order. The exhaustive grid loader accepts unordered rows. Other syndrome geometries fall back to the generic search. Packed qubit indices limit this build to n <= 65536 for the grid search, and its dense tables scale quadratically in L.
