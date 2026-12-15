## Recognise it by
- A two-block torus bicycle code has q=270b+15i+j, with i modulo 18 and j modulo 15. Both sides have 270 weight-six checks and degree three; ranks 266/266, k=8. No disjoint covering class exists. Same-side rows meet at most once.
- X rows translate the two triples {(1,2),(8,2),(17,7)} and {(9,13),(10,4),(17,0)}. Z rows use their negatives in opposite blocks. Two independent shifts have orders 18 and 15 and two qubit orbits. Block swap with negation exchanges the row sets.
## What worked
- Adapted library 0020_code16 from one-dimensional cyclic orbits to all translations of a rectangle, deriving the rectangle from the supplied syndrome rows and validating each generating translation on the supplied stabilizers.
- Pair selected qubits inside every even syndrome check. The resulting simple cubic graph has a short cycle by the Moore bound, hence the induced Tanner graph contains a shortest simple polygon with at most that many qubits.
- Enumerate chordless polygon supports with a return-distance bound; root at a representative and deduplicate their translates. For each seed only consider extensions without a shorter polygon.
- Minimize (weight, first-block weight) lexicographically. A stabilizer intersection cannot exceed half in this ordering, since adding that stabilizer would improve the score.
- At an odd check, divide completions by the first admissible selected variable. A proper zero-syndrome subset either gives a smaller logical or is a removable stabilizer.
- Pack disjoint odd constraints. Expand through even rows to cancel already charged variables; each disjoint residual parity equation costs an additional qubit.
- Column degree three forces all kernel weights even. Gaussian elimination on supplied stabilizers tests each closed support.
- For W=30, a cubic graph of girth at least nine needs 46 vertices (1+3(1+2+4+8)). A paired cycle gives a closed nonbacktracking Tanner walk, even if a check label repeats. Its shortest simple Tanner cycle has at most eight qubits.
- A shortest Tanner cycle is chordless, since a chord or an additional check between nonconsecutive vertices would shorten it. The seed DFS visits every such cycle and retains one translate. In an extension, distinct checks at a new qubit must not connect old qubits by a path short enough to form a smaller cycle.
- For the disjoint constraint bound, sum a tree of check equations over GF(2), with the odd root and even descendants. Every previously charged available variable occurrence cancels in a parent-child pair. All remaining columns in these equations are then marked as charged for subsequent trees.
## Measured
- The final public-entry-point run bash certify.sh code.json X 31 independently excluded the X sector (125,321,174 nodes, 10,980 admitted seeds); the internal cutoff rounds down by proven parity.
- Exact d_X=d_Z=32. The published witnesses of weight 32 verify. The specialized solver also found weight 32 in both sectors when the witness changed visitation order only.
- At cutoffs four and six the independent generic and polygon searches agreed in both sectors on original and planted instances; both located verified planted weight-six logicals.
## What did not work
- Pure-block enumeration and a meet-in-the-middle search on cyclic torus translation quotients of order at least five found best weight 36, above the published weight 32.
## How to run the tools
- Run bash certify.sh code.json Z 26 or substitute X or a planted file. Run python validate.py code.json answer.json for planted controls, generic comparisons, sector exchange and guided upper cutoff checks.
- Run python torus_upper.py code.json Z 18 15 32 to enumerate pure words and periodic candidates through weight 32.
## Limits
- The polygon solver expects six distinct entries per syndrome or stabilizer row, three syndrome checks per qubit and no syndrome Tanner squares. Any subgroup used for reduction preserves both supplied row sets. If no matching rectangular presentation is found, it uses identity only.
