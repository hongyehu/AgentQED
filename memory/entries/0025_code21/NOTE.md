## Recognise it by

- n=1068, four classes of 89 weight-12 X checks and four of 89 weight-12 Z checks. Both ranks are 353. Each class partitions the qubits, distinct checks on the same side share at most one qubit, and opposite intersections have size zero or two.
- Write q=89*f+t with 12 fibres. Each class consists of cyclic translates of twelve monomial entries. Every column has degree four per side. Both Tanner graphs have 4,361 hexagons and no squares.
- The cyclic shift has order 89. A fibre permutation and reflection of t exchanges the complete row sets. Check the exchange on every row before transferring a sector result.
- The initial search used cyclic paired-row programs for code7, which has fewer fibres (see `0009_code7`). The new finite-field covering method substantially improves the cutoff.

## What worked

- Pair a syndrome-zero support inside the first parallel class. Each pair is an event at one row t. Weight 2k gives k events, with repetitions allowed. The covering class forces even weight.
- Embed t as the field element x^t in GF(2^11), using x^11+x^7+x^6+x+1. The dimension-12 affine function space induces a binary evaluation code on the events. The ranks and parity-check column multiplicities force all but at most three events into one codimension-two affine flat through weight 30. See flat_proof.md for the case analysis.
- Quotient affine flats by the order-89 shift. Try all four main cosets of 7,843 gradient spaces. A deterministic covering design shortens large flats while retaining every possible set of occupied rows. Recursion over disjoint groups covers all feasible splits of the occupancy.
- Eliminate the eleven even star pairs of each inside row against the remaining checks. Join outside pair syndromes after reduction; a true solution always passes the hash. Enumerate every local kernel lift and check full syndrome and stabilizer membership.
- A bit frozen across the remaining kernel cannot be canceled. If labels are all distinct, three frozen hits in one row also exclude that branch. Neither filter discards a feasible lift.
- The path for repeated row labels extends the 11-main-row three-coset search through physical weight 30. Fused mode 6 uses that prerequisite. Mode 7 handles repetitions directly. Modes 10, 11 and 12 cover zero, one and two monochromatic outside events.
- The affine search found verified Z logicals of weights 36 and 34, improving on a weight-38 patch construction and the published 84. Solving again on the occupied rows gives an independent positive shortcut. The exchange gives X witnesses too.

## Measured

- Additional triple joins covered every original primary-class flat of size 24 through weight 32.
- Repeating the small-flat search with the second primary class gave 16126/16126 exclusions in mode 7, 16126/16126 exclusions in mode 8.
- Among main flats of size at most 21, the additional weight-32 ranges by mode were 7 covered 16126/16126, 8 covered 16126/16126. The large flats still require complete triple and four-event searches.
- Remaining cutoff 32 has the following range counts by solver mode, 7 = 512/31372, 10 = 31372/31372, 11 = 31372/31372, 12 = 31372/31372. See proof32/ in the run workspace. A complete exclusion requires all the applicable modes.
- The six shortening tables passed an independent exhaustive containment test over all target subsets at every used ground-set size (0.79 to 6.25 billion subsets per table).
- Controls in both sectors returned verified weight-12 logicals. Generic and specialised solvers agreed at small cutoffs. Positive upper witnesses were checked in both sectors.

## What did not work

- Continuing the prefix solver by another two weights was much more expensive than switching to affine erasures. Dense blocks of 23 or more rows make triple syndrome joins expensive. Size 21 works well for that case.
- The five-dimensional integer lift and random Gaussian patch search reached 38. The affine search found lighter operators.

## How to run the tools

- From the directory containing the sources run bash certify.sh code.json Z 12, or substitute the desired input, sector and cutoff. The final stdout line is machine-readable.
- The CLI rebuilds the syndrome data from the supplied matrices. For even cutoffs 24 through 32 it regenerates finite-field flats and combinatorial covers. The positive patch hint is optional and candidates are tested against the input.
- To inspect a covering table, run python flat_geometry.py flats.dat hyper.dat, then python covers.py 12 21 cover.dat, then g++ -O3 -march=native -fopenmp verify_fast.cpp -o verify && ./verify cover.dat. The independent verifier tests every target subset.
- To regenerate the faster 21-row design used in the ledger, run g++ -O3 -march=native -fopenmp small_designs.cpp -o small_designs, then ./small_designs 18 > little.dat, then python covers_opt.py 12 21 cover12_21.dat with flats.dat present.
- To look for lighter witnesses, run python random_rows.py code.json Z upper_rows.dat, then g++ -O3 -march=native -fopenmp random_rows.cpp -o random_rows. Run OMP_NUM_THREADS=48 ./random_rows upper_rows.dat 20 32 10000 32 81273. The arguments select erased rows, sampled buckets, trials, cutoff and seed.
- See flat_proof.md for the coverage proof and next32.md for the four-event patterns that arise at weight 32.

## Limits

- Final result is 32 <= d <= 34. The complete lower-bound argument applies to both sectors via a verified exchange.
- The field and flat search use these four cyclic classes, 89 rows per class and 12 qubits per primary row. The quota search works on related cyclic instances subject to its compiled limits. Controls may delete opposite stabilizers. All row-space tests must use the actual remaining generators.
- Only fully covered cutoffs are lower bounds. Random masks and searches with extra weight allowance are useful for upper bounds and never certify omitted cases.
