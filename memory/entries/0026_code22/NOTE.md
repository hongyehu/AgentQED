## Recognise it by
- There are 28,800 qubits, 14,400 weight-six checks of each type, column degree three, ranks 14,369 and k=62. Both Tanner graphs have girth eight. Opposite checks intersect in zero or two qubits. Neither sector admits an exact covering class.
- Write q=64(225b+15i+j)+t. The common order-64 time shift has 450 qubit orbits. The two 15-by-15 arrays have different types of qubit. No sector exchange was used.
- Gauge the edge voltages on spanning trees of the two degree-three bipartite factor graphs to separate the cyclic shifts. The input time origins depend on both coordinates.
## What worked
- Related cases 0010_code8 and 0017_code13 suggested the factor decomposition. Each classical matrix and transpose has a dimension-eight kernel of minimum weight 192. Pure quantum words split into classical slices.
- Lift two small-period classical words to sparse lists of monomials a,b. If Da=hα and Eb=hβ with a common cyclic binomial h, the two physical blocks (aβ,αb) cancel syndrome. Adjust monomial times to make the intervening arcs short. Direct integration at full period gave X weight 174 and Z weight 180.
- The best construction works first in the period-32 quotient. Lift period-two base words for Z, or period-one words for X, into the 32-cycle. Each integrated factor component is defined up to independent constant bits on the cyclic residues.
- For fixed sources, changing an integration constant changes a single row or column of the product. Compute the weight and a verified dual parity label of every local option after repeating into period 64. Minimize each local weight. If their labels sum to zero, choose the cheapest one-component change to a different label. Nonzero labels certify nonmembership and kit independently checks the physical support.
- This gave a quotient Z support of weight 72 and a quotient X support of weight 84. Their twofold repetitions have weights 144 and 168, respectively.
- Adapted polygon enumeration from 0024_code20. Pair the three incidences of each selected qubit with partners at its three even checks. The resulting simple cubic graph forces a short Tanner polygon by the cubic Moore bound. Enumerate shortest polygons up to the verified translation subgroup.
- A minimum logical has no nonempty proper zero-syndrome subset. Complete its polygon by branching on an odd check, with earlier siblings forbidden. No completion in this root case can have a shorter polygon.
- Choose a minimum of (weight,first-block weight). A single stabilizer, an overlapping pair, or a tested sum that improves this tuple excludes the branch. At the seed, enumerate small stabilizer sums and exploit equal-weight replacements that leave all future additions disjoint. See search.cpp for the exact tie conditions.
- Among the minima choose the least Tanner girth and then the least additive fibre priority. An equal-size replacement polygon cannot share a new qubit with the unselected extension, since that would shorten the word. If the replacement is cyclic it cannot increase the girth, so a strict priority decrease is impossible.
- Every disjoint odd parity equation needs a different future qubit. Xoring an even equation into an odd equation preserves its parity and can produce another disjoint cut.
- The outward binary tree at each polygon spoke is injective whenever its internal path lengths are shorter than the root girth. Allocate each future qubit a total price of at most one across roots, minimize the price of each root's possible trees by dynamic programming, and add the minima. This bounds total future weight even if different roots meet.
- The proof solver rebuilds the Tanner graph, stabilizer echelon basis, block and fibre labels, and the valid subgroup from the input. Syndrome and row-span checks classify every completed word.
## Measured
- Both independently generated weight-six planted controls returned witnesses accepted by kit verify. The separate generic Tanner search agreed at cutoffs four and six. The certificate also returned full-code witnesses at the known mixed witness weights.
- Cutoff 52 also finished in both sectors. The local chain test computes the actual symmetric difference with its stabilizer sum before pruning. 
## What did not work
- Pure-factor words stop at 192. Treating the displayed fibre voltages as separated before gauge fixing fails. A base-graph isomorphism on its own does not establish a sector exchange.
- Additional parity cuts, broad path enumeration, and local phase searches did not by themselves close the gap. Incomplete searches and quotient-only exclusions give no general lower bound.
- A two-word cyclic search compared about half a million distinct product supports per sector, including their time shifts. The subsequent five rounds of local combinations kept the minimum observed X weight at 174 and Z weight at 180.
- At cutoff 54 only two of sixteen polygon partitions finished on both sides. Neither this partial run nor a subcode result increases the full-code lower bound.
## How to run the tools
- Run bash certify.sh code.json X 52 or substitute Z. QD_THREADS sets the OpenMP thread count. The final stdout line is the verdict. Intermediate diagnostics go to stderr.
- Run python gauge.py code.json to validate the product coordinates. Run python upper.py code.json X 2 10 for the mixed witness search. Verify a support list using kit verify code.json --sector X --support @support.json.
- To reproduce the independent scalar-filter experiment, compile g++ -O3 -march=native -std=c++17 -fopenmp metric.cpp -o metric and run python metricjob.py X 2 6 4 with code.json in the current directory. It also produces a weight-174 X candidate.
- Run bash certify.sh code.json Z 144 and bash certify.sh code.json X 168 to regenerate and check the quotient witnesses. The full physical minimum found is in answer.json.
## Limits
- The witness program assumes the two 15-by-15 square factors and period 64. The complete certifier requires degree-three syndrome columns, weight-six rows and no Tanner squares. It supports control files with missing same-sector stabilizers. All negative results require complete runs.
