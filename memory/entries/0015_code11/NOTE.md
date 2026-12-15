## Recognise it by

- 4,770 qubits, 2,025 weight-14 checks per sector, both ranks 1,993 and k=784. Degrees five and nine, no disjoint covering class, 5,040 Tanner squares per side and cross-intersections zero or two.
- q=45f+t. The first 81 fibres form a row-major 9 by 9 U array and the last 25 form a row-major 5 by 5 V array. Simultaneous cyclic translation has order 45 and 106 orbits. Transpose both arrays at fixed t to exchange the full generator sets.
- The X-check at (r,j,t) reads U[i,j,t+A[r,i]] and V[r,s,t-A[s,j]]. Read the five rows of A from the first nine symbols of X-checks 405*r. geometry.py validates every row and the supplied stabilizer subset.

## What worked

- The exact distance is 46 in both sectors. A weight-46 full-period pure Z witness arose while probing shortened U kernels. At period 15 a weight-16 factor word had already given weight 48.
- Started with library 0011_code9. Kept generic.py and adapted its slice compatibility, event ordering and stabilizer-overlap arguments. The 405-bit pure factor has dimension 184, requiring a new occupied-check covering proof.
- Pure words split into individually closed U columns or V rows. At least one component of a logical sum is logical. Enumerate the four-dimensional pure V kernel directly.
- A pure U slice through cutoff W has at most K=floor(W/2) occupied times in the first check class. Pad the occupied times to K and split by residue modulo five. Translation puts the count tuple in canonical cyclic order. Translation by five normalizes one chosen residue pattern.
- Explicit nine-position covering designs give supersets of each count. Their products cover every K-set and retain at most 23 times here. audit_design.py checks every local subset and all count tuples. Each retained time contributes eight independent parity pairs. Incremental GF(2) elimination visits every shortened kernel, enumerating the new coset whenever a column dependence appears.
- Each monomial cell equates the parity of its U column and V row. All fourteen slices share parity. Mixed even words are split by active slices. Empty neighbors impose homogeneous constraints. Their exact small-word lists or affine kernels lower-bound the positive slice cost.
- A slice must change one bit per marked cell position. For two constrained cells its symbols are edges in a 90-vertex bipartite graph. Pairing the marked vertices by shortest paths lower-bounds the number of symbols. Joint singleton tables exhaust one, three and five symbols via a distinguished singleton and at most two cancelling pairs.
- A small dictionary lists every completion through three on any two cells modulo translation, then checks all known cells and exclusions. Larger lists branch on the first incident symbol selected at an odd position. After closure a further piece starts at its least unused symbol. A tight cell must lose a mark on every remaining step. Small affine kernels are directly enumerated.
- For odd words through 44, select the two least V rows under (weight,index). If both have weight at most three, enumerate their slice shapes modulo translation and test all relative shifts. A table from U singletons and triples gives each U-column floor 1, 3 or 5. Independent failures add. The 45-bit masks test all shifts together.
- Otherwise at least four V rows weigh five or more. The V block costs at least 21, leaving at most 23 for nine odd U columns. At least two U columns are singletons. Fix the two least singleton indices, their fibres and relative shift, allowing each possible exceptional V row. Both root constructions continue with the actual cell masks and remaining weight budget.
- The least feasible (weight+priority,index) slice event occurs before all slack can be spent. Skipping a feasible parity event costs at least two. Enforce the corresponding competitor floors. Flipping an actual stabilizer cannot improve (total weight,U weight) in a chosen minimum representative. Reduce leaves against the actual stabilizer span.
- Original and planted small-cutoff verdicts agree with the independent generic search. Both weight-14 controls and their weight-42 three-symbol configurations give kit-verified positives. The standalone pure shortening search reconstructs an endpoint witness independently of answer.json.

## What did not work

- Direct Gray enumeration of the dimension-184 pure factor is infeasible. The shared cyclic coordinate requires a separate mixed proof.

## How to run the tools

- Run `bash certify.sh code.json Z 44` for the exclusion or `bash certify.sh code.json X 46` for a positive. Set QD_THREADS for the CPU count. The certifier rebuilds the factor and covering design from the supplied input for each exclusion.
- To reconstruct a witness without the saved answer, run `QD_CORE=1 python prepare.py code.json Z 44 sector.data`, `python covering.py export 18 23 proposal`, `g++ -O3 -march=native -std=c++17 -fopenmp coverpure.cpp -o coverpure`, then `OMP_NUM_THREADS=48 ./coverpure sector.data 46 proposal sample`. This sample mode can only give a witness or an inconclusive result.
- Run `kit sym code.json -o sym.json` and `python validate.py code.json` with answer.json available. For the covering audit use `python covering.py export 22 23 cover44` followed by `python audit_design.py cover44`. Build audit_bounds.cpp and audit_catalog.cpp with the same g++ flags and run each binary with arguments `sector.data 44`.

- Reproduce the initial periodic upper bound with `python periodic.py code.json Z 15 1000`. This auxiliary sampler verifies its proposal with kit.

## Limits

- The implementations check the 45-period, 9/5-square presentation. The syndrome side must be complete. Stabilizer deletion controls are supported. Translation reduction in mixed searches requires invariance of the actual stabilizers. The pure search tests all back-translations when needed.
- The paired odd-root proof is enabled for even cutoffs 36 through 44 on translation-invariant inputs. Other supported cutoffs use the whole-slice recursion, the smaller single-window pure search or verified positive proposals. Native x86 BMI2 and OpenMP are used.
