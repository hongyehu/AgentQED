## Recognise it by
- Here n = 2·85² = 14,450, k = 128 and each sector has 7,225 weight-six checks of rank 7,161. Both sides have column degree three, girth six, same-side intersections of size at most one, and cross-intersections of size zero or two. Six does not divide n, ruling out a disjoint covering class.
- Use q = b·m² + mi + j, b in {0,1}, i,j modulo m = 85. X-check (i,j) contains (0,i+a,j) and (1,i,j−a), a in F = {0,1,16}. Transposing i,j gives all Z-checks. Two order-85 translations and a block swap give one orbit.
- Library case 0004_code3 used the same product with m = 63 and different shifts. Extract both shift sets from the input, then check every syndrome row and the available stabilizer rows.

## What worked
- Write the two blocks as U,V and the two circulants as A,B. The cycle equation is AU+VB=0 and full stabilizers are (SB,AS). This instance has A=B.
- For each c in ker B and h in ker Aᵀ, Uc lies in ker A and hᵀV in the left kernel of B. Each projection has weight at most the support weight, and every stabilizer projects to zero.
- These projections detect every full-code logical. If U kills ker B, factor U=SB. Put R=V+AS. Then RB=0. If all hᵀV vanish too, every column of R lies in im A. Choose a linear section L of A on im A. T=LR satisfies AT=R, TB=0, so (U,V)=((S+T)B,A(S+T)).
- Binary integer elimination gives a factor-kernel basis. Gray-code enumeration visits all nonzero factor words. Put a minimum word in one column j with c_j=1 to attain the bound, or put a minimum left-kernel word in one row i with h_i=1.
- Adapted the product and generic certifiers from 0004_code3. Reversal takes each circulant kernel to its transpose kernel, and equal shift sets share the same enumeration. This cuts two minimum-weight enumerations to one here. Each kernel word changes by one basis XOR per step.
- Odd column degrees make every cycle even. On deleted-stabilizer controls, a loss of span exposes an omitted full stabilizer. For a mixed full stabilizer, a nonzero U-row is in row(B) and a nonzero V-column is in col(A), so their weights add. Nonzero and distinct kernel column signatures exclude dual weights one and two. A pure cycle has weight at least a factor distance.
- If the projected lower bounds leave a gap on deletions, fall back to generic exhaustive search. It branches on an odd check that must be touched and bounds the syndrome weight by the remaining qubit count times maximum degree. Fix the smallest qubit as root. Stop at a zero-syndrome subset since it or its complement would give a smaller logical if the subset were proper.

## Measured
- The length-85 factor has rank 77 and nullity eight. Direct enumeration gives one zero word, 170 words of weight 40 and 85 of weight 48.

- The symmetry-respecting planted controls removed all stabilizers on the specified side. Both algorithms excluded through five and found weight six in each sector, with all four returned supports passing kit verify.
- An independent recurrence check reproduced the weight enumerator. Extend each of the 65,536 possible 16-bit prefixes by w[i+16]=w[i]+w[i+1] mod 2, then check the wrapped equations at period 85. Exactly 256 seeds survive.

## What did not work
- No covering class exists, so the covering-class slice construction does not apply.

## How to run the tools
- Run `bash certify.sh code.json Z 39` for exclusion and `bash certify.sh code.json X 40` for a witness. Search counts and timings go to stderr and the last stdout line is JSON.
- Use `python3 generic.py code.json Z 6` for an independent bounded Tanner search.
- For a control run `kit sym code.json -o sym.json`, `kit control code.json --sector Z --sym sym.json -o control_Z.json`, then `bash certify.sh control_Z.json Z 6`. Substitute X for Z to test the other sector.

## Limits
- The fast path recognizes two square, row-major blocks with the stated axis convention, a full syndrome side and a subset of canonical stabilizer generators. Other presentations take the generic path.
- Factor enumeration costs exponentially many steps in the factor nullity. The dual signature test gives lower bounds through three. The generic fallback is exponential and intended for small cutoffs.
