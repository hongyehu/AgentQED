## Recognise it by
- 930 qubits, 465 rows per type, ranks 456/456, k=18. Every row has weight six and every column has degree three on either side. Same-side rows meet at most once; 930 Tanner hexagons per side.
- Qubit 465b+t lies in one of two consecutive cyclic blocks. X row i reads offsets {0,1,19} and {0,141,238}. Z rows reverse and swap them. Simultaneous shift by one has two orbits. Swapping blocks and negating t exchanges the entire presentations.
- There is no exact covering class. The real cyclic convolution by 1+x+x^19 is invertible since this trinomial has no unit-circle root. An exact cover would require its unique constant solution 1/3 to be binary.
## What worked
- Exact result d_X=d_Z=36. The supplied weight-36 Z support verifies, and the complete search through 34 excludes every lighter even weight.
- Reused the exact polygon solver and independent checker from 0018_code14. They infer the period and both row sets directly; this case changes the period from 315 to 465 and both shift sets.
- Pair incidences at each occupied even syndrome check. Each selected qubit contributes three edges to a simple cubic graph, so the Moore bound forces a short cycle. A nonbacktracking Tanner walk from this cycle contains a chordless shortest Tanner polygon. Enumerate these polygons up to verified cyclic shifts.
- Extend each possible shortest polygon at an odd check. Branch on the first chosen available qubit in that row to partition the completions. Reject additions forming a shorter polygon.
- Minimize (weight, weight in first block) lexicographically. Adding any supplied stabilizer cannot improve that score. Precomputed six-bit overlap tables prune all violations.
- A minimum logical has no proper nonempty zero-syndrome subset, since either the subset or its complement is a smaller logical. At zero syndrome, use binary elimination against actual supplied stabilizers.
- Pack odd linear combinations of checks whose available variable sets are disjoint. Each needs a separate additional qubit. Tree expansion cancels already charged variables using even rows, and charging a superset is conservative.
- Supports are even by summing all syndrome rows. Verified sector exchange transfers each full-code exclusion to X.
## What did not work
- Trying cyclic coordinate permutations, unwrapping and dividing out a common polynomial factor produced a verified weight-54 Z logical. The supplied witness has weight 36.
## How to run the tools
- bash certify.sh code.json Z 34 compiles and runs the exact cutoff search. Substitute X or the path to a control as needed. QD_THREADS sets the thread count.
- python3 validate.py code.json answer.json recreates both planted controls, checks the exchange, compares small cutoffs to generic.py, and tests the witness cutoff in both sectors.
- python3 algebra_upper.py code.json Z outputs the polynomial candidate as JSON. Use kit verify on that support.
## Limits
- Syndrome columns must have degree three, input rows weight six, and same-side syndrome checks no shared pair of qubits. The loader verifies these hypotheses and only uses shifts that preserve all supplied rows. The sector-exchange inference applies to the original code and must be checked separately on other inputs.
