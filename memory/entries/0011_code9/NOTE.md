## Recognise it by

- This code has 861 qubits, 420 weight-nine checks on each side, ranks 408/408 and 45 logical qubits. The 525 degree-four and 336 degree-five qubits form separate blocks. Nine does not divide 861, so no disjoint class covers the qubits. Each Tanner graph has 378 squares and 1890 six-cycles.
- Write q=21f+t. The first 25 fibres form a row-major 5-by-5 array U and the last 16 a row-major 4-by-4 array V. Shifting t by one has order 21 and 41 orbits. Transposing both arrays at fixed t exchanges the exact generator sets.
- Each of the 20 blocks of 21 X-checks reads five monomials in one U column and four in one V row. The check at (r,j,t) reads U[i,j,t+A[r,i]] and V[r,s,t-A[s,j]]. The four rows of A are (0,0,0,0,0), (0,2,20,2,11), (0,10,13,11,3), (0,17,4,6,11).

## What worked

- Both sector distances are exactly 26. Each supplied witness verified. An independent exhaustive search for pure X logicals found a different weight-26 U witness. The minimum pure V logical has weight 42.
- Adapted library 0010_code8, changing the dimensions, the loader, and the local bounds. The monomial geometry equates the parity of every U column to that of every V row. All nine slices have one parity. An odd word thus occupies all nine slices; an even active slice costs at least two. Compared with that entry, no graph matching is needed to bound the cost of satisfying one cell.
- A pure word splits into individually closed slices. If their sum is logical then at least one slice is logical. Gaussian elimination gives the two kernel dimensions 24 and 3. Gray enumeration visits every kernel word, and a GF(2) row-space test checks it at every equivalent slice location.
- For a mixed word, enumerate the active slice set and the common parity. Empty slices prescribe zero at all neighboring cells. Between two active slices the 21-bit syndrome contributed by one must equal that contributed by the other. When the actual stabilizer rows admit translation, move a selected bit in the first occupied fibre of the first chosen slice to position zero.
- A fixed slice determines one target mask on each opposite slice. A proposed slice must match all its known cell masks. At an odd position, branch on its first unused selected incident qubit, which must exist. At zero residual syndrome, emit the current slice and start any further piece at its first unused qubit. For short completions a three-qubit table gives the same list; for small affine kernels enumerate all solutions.
- The popcount of a target lower-bounds slice weight since one qubit contributes one bit per cell. For any pair of cells, enumerate all nonempty supports through five modulo translation, storing minimum weight by rotation-invariant cyclic correlations. Collisions can only reduce the lower bound. If a target is zero, treat the empty completion separately.
- Disjoint slice costs add. At a node give each remaining slice floor l and fixed priority p. Form slice events (l+p,i),(l+1+p,i),... and merge in lexicographic order. Some completion event lies among the first remaining_budget-sum(l)+1 events, since skipping each event costs one extra qubit. Select the least actual (weight+p,i), propagate its implied floors, then round floors to the common parity. This represents every feasible weight allocation.
- Choose a minimum-weight logical with least U weight among ties. Any stabilizer flip improving that pair contradicts the choice, so partial overlaps already beyond the allowed threshold can be discarded. At a closed leaf, reduce the complete support against the actual stabilizer space.
- Direct mode repeats the cutoff with plain position branching, popcount bounds, and no pair tables, affine shortcut, or stabilizer-overlap pruning. It also excludes through 25.

## Measured

- The generic and specialized searches agreed at cutoffs 3 and 5 on both originals and controls. Both searches found both planted weight-nine operators at cutoff nine. The exhaustive core with positive proposals disabled found verified witnesses at both weight-26 endpoints and on both controls.

## What did not work

- The classical slice minimum supplies an upper bound. It does not alone rule out lighter mixed logicals in this product, since the two factors use a shared cyclic coordinate.
- A global even-weight shortcut would lose all odd-parity cases, including the planted logicals. Use the common slice parity.

## How to run the tools

- From the tool directory run `bash certify.sh code.json Z 25` or `bash certify.sh code.json X 25`. At 26 either sector returns a witness. Use `QD_DIRECT=1 bash certify.sh code.json Z 25` for the simpler repeat. Set QD_THREADS to control OpenMP parallelism.
- Run `python3 validate.py code.json` to regenerate both controls, check the exchange, compare against the generic search and verify all positive results with kit.
- Run `python3 factor_upper.py code.json X pure_X.json` and `kit verify code.json --sector X --support @pure_X.json` to independently reconstruct the upper witness.

## Limits

- Designed for these 5-by-5 and 4-by-4 arrays of 21-bit fibres, cyclic monomial cells, at most 420 stabilizer rows, and pure kernels of dimension at most 35. The actual syndrome rows, cyclic maps and stabilizer spaces are rebuilt on each run. Orbit reduction is conditional on invariance of the input row sets. The optimized cyclic correlations use native x86 carryless multiplication.
