## Recognise it by

- 4,350 qubits, 1,575 independent checks per sector, dimension 1,200. Check weights 18/19, column degrees 5/6/13, 7,950 Tanner squares per side. Fibre count equations with rational ranks 21 and 22 exclude a disjoint covering class.
- Write q=75f+t. The first 49 fibres form a row-major 7 by 7 array U, the last nine a row-major 3 by 3 array V. Common translation has order 75 and 58 orbits. Transposing both arrays at fixed t exchanges the full check sets.
- Check (r,j,t) couples U column j with V row r by cyclic offsets from a 3 by 7 matrix A, diagonal monomials and binomials elsewhere. Read the actual offsets with geometry.py. Library 0016_code12 has the same arrays at period 91.
- Exact result for this instance: d_X=d_Z=25. In the pure factor fibre i=3 the three binomial differences 12,30,24 generate the multiples of three modulo 75. Selecting one of their orbits in U[3,0] gives 1575,1578,...,1647. Both it and its transpose verify.

## What worked

- A pure logical has a logical slice, since same-side slices close independently and their sum is nontrivial. The pure V kernel is zero. The pure U factor has length 525 and dimension 300.
- Adapted geometry, the mixed slice solver, the generic cross-check and redundant information blocks from 0016_code12. Replaced period-91 constants and its optional V-root acceleration. The primary Reed–Solomon cover and adaptive completion below address the short masks arising at period 75.
- For mixed words fix the active U columns and V rows. Each fixed slice prescribes a syndrome mask at each crossing. Three known U columns leave an exactly enumerable affine space on each V row.
- Disjoint slice floors add. Odd vertices in one cell require paths or monomial endpoints. Hashed exact lists through three symbols constrain one or two cells; collisions weaken the bounds. In U columns 3–6 the first three fibres have even weight by cell parity.
- Among the first 1+slack weight events ordered by (weight+priority,index), one is attained: each skipped event costs a qubit. A minimum representative minimizing U weight cannot improve by flipping any supplied stabilizer. Search whole supports against the actual span.
- For pure U, W symbols touch at most W occupied times in a chosen check row: they contribute at most 2W incidences, and occupied checks have positive even degree. A binary selector space of dimension >W therefore has a nonzero element vanishing on those times.
- At W=24 evaluate P(x)=c0+c1*x+...+c6*x^6 at the 15 nonzero GF(16) elements in power order, with c0 binary and the other coefficients in GF(16). Map each four-bit value to five bits by appending parity. This is an injective dimension-25 binary selector. At least nine nonzero evaluations give mask weight at least 18. At W=19 use five full nonconstant coefficients (dimension 20).
- Translation by five scales each coefficient. Normalize the first nonzero coefficient in its cyclic orbit and enumerate all suffixes. Erase any coordinate touching a masked time. Restore all physical shifts when testing against an asymmetric stabilizer subset.
- A surviving check of degree one forces its symbol to zero. Gaussian elimination on the remaining three syndrome masks gives the entire shortened kernel. A light word is light on one of several disjoint full-rank projections. Slightly redundant projections permit equal-syndrome joins of their ordered halves.
- In a hard residual, partition the live times of a check row into g disjoint groups. One group has at most floor(W/g) occupied times. Try every nonzero selector in a local space of dimension 1+floor(W/g) on that group. Systematic columns guarantee rank. Randomness only chooses a basis with better minimum mask weight. Every nonempty mask removes a live coordinate, reducing dimension. Exact coefficient enumeration is the fallback.

## Measured

- Both planted controls yielded kit-verified weight-18 witnesses with deletion proposals disabled. Generic and specialized searches agreed at 2 and 3 for both original and control sectors. The original endpoint verified in both sectors.

## How to run the tools

- Run `bash certify.sh code.json Z 24` for exclusion or `bash certify.sh code.json X 25` for a witness. QD_THREADS controls OpenMP workers. Sources build on first use.
- Run `python3 validate.py code.json` for the kit controls, generic cross-check and endpoint checks. Run `python3 geometry.py code.json` to reconstruct both presentations.
- For pure search alone run `QD_NO_PROPOSALS=1 python3 prep.py code.json Z 24 sector.data`, build `g++ -O3 -march=native -std=c++17 -fopenmp factor.cpp -o factor`, and run `OMP_NUM_THREADS=48 ./factor sector.data 24`.

## Limits

- The specialized path validates the 7/3-square array layout, period 75, offsets and diagonal-monomial pattern. Span tests and symmetry checks use the actual input rows, including deletions. A generic fallback handles incomplete syndrome presentations. For another period, redesign the selector evaluation length and inner code and recheck every dimension and data bound.
