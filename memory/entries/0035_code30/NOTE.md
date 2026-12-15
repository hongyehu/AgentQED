## Recognise it by

- This instance has 576 qubits, 288 weight-nine generators per sector, ranks 274/274 and 28 logical qubits. The two Tanner graphs have 1848 (Hx) and 1872 (Hz) four-cycles. Intersecting opposite checks share two qubits. An exact-cover test finds no covering class of individual checks.
- Write q = 36t + 6a + b for a,b = 0..5 and t = 0..15. Nine consecutive rows at indices 9(16l+t)+j make one patch. Each of the two layers l partitions the physical qubits into sixteen 6-by-6 patches.
- For Hx the fibres in cell (a,b) of the two patches indexed by t are t and L_a(R_b(t)). For Hz they are L_a(t) and R_b(t). The left and right families commute with each other, and each generates a regular group of order 16. Kit finds two commuting involutions, 144 qubit orbits and no sector exchange.

## What worked

- All 36 local nine-bit columns are distinct and nonzero. A nonempty local kernel word costs at least three qubits, so a weight-at-most-23 support meets at most seven patches in either layer.
- Pad each active set to seven patches. A greedy cover of the 11,440 seven-subsets uses 2,198 eight-patch blocks and explicitly checks coverage. The support must lie in one of the 2,198 squared intersections.
- For a fixed first-layer block A, eliminate the local syndromes separately on each second-layer patch restricted to A. These local kernels have disjoint coordinates. Eliminating their first-layer syndromes gives the entire shortened kernel. A prefix trie reuses elimination pivots across second-layer blocks and rolls them back after each branch.
- Each kernel basis word carries evaluations on a basis of ker(stabilizers) modulo syndrome rows. On the syndrome kernel, all evaluations vanish exactly on the stabilizer span. Elimination on the labels splits the shortened kernel into logical representatives and a zero-label basis.
- Search each nonzero label coset. Its word on coordinates outside the remaining generator union is fixed, so its weight there lower-bounds every completion. Packed XOR and popcount handle up to 512 retained qubits.
- For expensive cosets an invertible change of basis isolates the common toggle of a largest set of coordinates with identical coefficient columns. Search both choices and charge the frozen coordinates. The large-dimension fallback bounds future cost by summing lower bounds on disjoint patch projections.
- Both planted controls returned verified weight-nine logicals. The generic and patch programs agreed at cutoffs four and five on both original sectors and their respective controls. Both cutoff-24 endpoints returned independently verified witnesses.

## Measured

Rectangle counts grew by 10.8 and 15.9 times per three-weight step. Coset nodes grew by 24 and 37 times for X, and 31 and 29 times for Z.

## What did not work

The ordering in 0034_code29 interleaves the fibres and the patch checks. Applying that loader unchanged groups unrelated rows here. Both sectors require their own exclusion.

## How to run the tools

- From the tool directory run `bash certify.sh code.json X 23` and `bash certify.sh code.json Z 23`. Use cutoff 24 for the endpoints. Set QD_THREADS to control parallelism.
- Run `python3 upper.py code.json X 24` and `python3 upper.py code.json Z 24` to reproduce the one-sided construction. Each positive return invokes kit verify.
- Run `python3 geometry.py code.json` for the fibre identities, exact-cover tests, automorphism order and cycle counts. Run `python3 audit.py code.json` with answer.json present for control, generic and endpoint checks. Include upper_X.json and upper_Z.json to audit both saved constructions.

## Limits

The loader requires the complete syndrome-side patch presentation in the specified order. It rebuilds the patches, checks their local columns and derives logical tests from the supplied stabilizers, including when rows are deleted. The SIMD implementation uses AVX-512 popcount, at most 20 patches per layer, 14 retained first-layer patches and 64 logical labels. The wide Python fallback handles larger cutoffs or label counts for this instance.
