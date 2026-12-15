## Recognise it by
- This instance has 7938 = 2·63² qubits, 3969 checks per sector, ranks 3933/3933 and k = 72. Row degree is six and column degree three. There is no disjoint covering class. Each Tanner graph has girth six.
- The ordering is q = b m² + m i + j with b in {0,1} and coordinates modulo m = 63. Set F = {0,1,6}. X-check (i,j) uses (0,i+a,j) and (1,i,j-a) for a in F. Z-checks transpose the two coordinates. Translations have orders 63/63, block swap with negative transpose has order two, and together they give one qubit orbit.
- This is a square hypergraph product of binary circulants, a different family from library cases 0001–0003.

## What worked
- Read the two shift sets from the first syndrome row, regenerate every product row, and compare sets. Use row and column arrays U,V for the two halves.
- For factor matrices A,B, cycles satisfy AU+VB=0 and full boundaries are (SB,AS). For c in ker B and h in ker Aᵀ, Uc lies in ker A and hᵀV lies in the left kernel of B. Each projection has weight at most the support weight and vanishes on all boundaries.
- The projections detect all logicals. If U kills ker B, write U=SB. Set R=V+AS, so RB=0. If every hᵀV=0, the columns of R lie in im A. Choose a linear right inverse L of A on im A. Then T=LR gives AT=R, TB=0 and (U,V)=((S+T)B,A(S+T)).
- Enumerate factor kernels with binary integer echelon form and Gray-code traversal. A lightest ker A word in column j detects any c with c_j=1. A lightest left-kernel word of B in row i detects any h with h_i=1. Retain the lighter eligible witness.
- For deleted stabilizers, test each missing product row against the actual row span until finding one outside. A deletion changing the span always exposes at least one such row.
- For a mixed full boundary, any nonzero U-row belongs to row(B) and any nonzero V-column belongs to col(A). Their weights add. Kernel signatures with nonzero, distinct coordinate columns rule out dual weights one and two. Pure undetectable supports have weight at least a factor distance. Here these tests exclude every nonzero support below six, even after deleting stabilizers alone.
- The independent generic search branches on an odd check, since some remaining qubit must touch it. It fixes the smallest qubit, bounds unsatisfied checks by remaining weight times maximum degree, and stops at zero syndrome since a minimum logical contains no proper zero-syndrome subset.

## Measured

- Both planted controls excluded through five and returned independently verified weight-six witnesses. Both full sectors excluded through 31 and returned independently verified weight-32 witnesses.

## What did not work
- The greedy check partition had no covers. Exact product recognition made lattice-slice search unnecessary.

## How to run the tools
- Put the three tools together and run `bash certify.sh code.json Z 31` or `bash certify.sh code.json X 32`. Last stdout line is JSON.
- Generate controls with `kit sym code.json -o sym.json` and `kit control code.json --sector Z --sym sym.json -o control_Z.json`. Run `bash certify.sh control_Z.json Z 6`. Repeat with X.
- Run the independent cross-check with `python3 generic.py code.json Z 5`.

## Limits
- Product recognition needs two square blocks in row-major order and checks with the stated axis convention. The two shift sets may differ. The fast path needs the entire syndrome side and a subset of canonical boundary rows. Mismatches fall back to a complete Tanner search.
- Factor enumeration is exponential in factor nullity. The signature bound only detects dual distances through three. If it leaves a gap on a deleted-row code, the implementation uses generic exhaustive search at that cutoff. Generic enumeration is suitable for small cutoffs.
