## Recognise it by
- Two 576-site blocks on a 24 by 24 torus, q=576b+24i+j. Both sectors have 576 weight-six checks, column degree three, rank 574, and Tanner girth six. The code encodes four qubits.
- X rows translate triples A={(0,2),(0,16),(21,0)} and B={(0,1),(6,0),(10,0)}. Negate both coordinates and swap blocks for sector exchange. Shifts in i and j have order 24 and two qubit orbits.
- Color rows by i-j modulo three. Each of three disjoint classes covers every qubit once; either Tanner graph has 1,152 hexagons and no squares.
## What worked
- Adapted library 0021_code17. Its input-derived free torus translation group, polygon enumerator and exclusion engine apply to this square without changing the shift constants.
- New upper search splits each pure block by connected components before Gaussian elimination. In block 0 each of six components has 96 columns and local kernel dimension eight. Enumerating the 255 nonzero kernel words finds 48 weight-36 logicals per component.
- Pair selected columns at each even syndrome row to obtain a simple cubic graph. A girth-g cubic graph has at least the Moore number of vertices. Its shortest cycle gives a nonbacktracking Tanner walk containing a simple polygon no longer than this bound.
- Seed by a shortest chordless Tanner polygon. Generate all such polygons up to the Moore limit, fixing one vertex per free translation orbit and deduplicating translated supports. Graph distance to the root lower-bounds the length needed to close a polygon.
- Minimize (weight, first-block weight) lexicographically. An intersection exceeding half a stabilizer in this ordering could be shortened by adding the stabilizer.
- Extend through an odd row by its first admissible selected column; deleting earlier alternatives partitions the completions. Reject any extension that creates a shorter polygon than its seed.
- A proper zero-syndrome subset of a minimum logical would itself be logical or could be removed. A closed support is tested by GF(2) elimination against the supplied stabilizers.
- Pack disjoint odd row equations for the remaining columns. Add even rows in trees to cancel every previously charged available column, charging the residual odd equation for one additional column.
- Every kernel word is even since the sum of one row class is all ones. Negating coordinates and swapping blocks maps each entire generator set to the other.
## Measured
- At cutoff 34 a cubic graph of girth nine would require 46 vertices, so a shortest polygon uses at most eight qubits. There were 9,477 polygon orbits, with 6,204 admitted after stabilizer tests. The exhaustive exclusion and even parity prove d >= 36.
- Exact result for this instance: d_X=d_Z=36. A Z witness was verified by kit; its exchanged X witness also verified. Both searches agreed at 4 and 6 on the original and on each sector's control; both returned verified weight-six control witnesses. The polygon engine also reached verified weight-36 witnesses with the known support affecting branch order only.
## What did not work
- The toolkit's greedy coloring misses the three exact covering classes. Enumerating a whole pure-block kernel before splitting it would require up to 2^48 iterations.
## How to run the tools
- Run python local_upper.py code.json Z > upper.json and kit verify code.json --sector Z --support @upper.json.
- Run bash certify.sh code.json Z 34 (also accepts X or an appropriate planted-control file).
- Run python validate.py code.json answer.json for controls, the independent generic cross-check, sector exchange and upper-cutoff checks.
## Limits
- The polygon solver requires degree three, weight-six rows and no Tanner squares. Its optional torus symmetry must preserve both supplied row sets. The local kernel enumeration skips components with kernel dimension above 22.
