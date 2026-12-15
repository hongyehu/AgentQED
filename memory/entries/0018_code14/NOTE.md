## Recognise it by
- The 630-qubit code has two blocks of length 315. Every check has weight six and each qubit has degree three on both sides. The ranks are 309 and 309 and the code encodes 12 qubits.
- Index q=315b+t. Each row translates the previous one by one in both halves. The Z syndrome equation is (1+x+x^8)u+(1+x^52+x^229)v=0 modulo x^315+1. Block swap and t -> -t exchange the generator sets. The cyclic group has two qubit orbits.
- Neither side admits a disjoint covering class. The second trinomial has no complex unit root, so a binary cover would have to equal the real constant solution 1/3. Each Tanner graph has 630 hexagons and no squares.
## What worked
- The independent exhaustive result here is d_X=d_Z=34. The published upper witnesses attain the proven minimum.
- Adapted the polygon search from 0008_code6. Pick the longest verified common translation on contiguous fibres that preserves both blocks. This input has only two fibre roots versus ten in the library case.
- Pair the three incidences of each qubit with other selected qubits across its three even checks. The resulting simple cubic graph gives a short cycle by the Moore bound. A shortest Tanner cycle of the support is chordless.
- Enumerate chordless cycles with a BFS return-distance bound, then quotient by verified translations. Grow a minimum logical around a shortest cycle. A new qubit that would create a shorter cycle can be discarded.
- Minimize total weight then first-block weight. Complementation by a supplied stabilizer precludes any overlap that improves that ordered score. A proper undetectable subset either is a smaller logical or can be removed.
- Branch at an odd check and partition by its first included remaining qubit. An odd linear combination of checks needs at least one completion qubit. Pack disjoint such combinations by recursively cancelling already charged qubits with even-syndrome checks. Row-incidence masks and bitset adjacency make these tests inexpensive.
- At zero syndrome, perform exact binary elimination modulo the supplied stabilizers. The sum of all checks forces even weight. One verified block swap and time reversal transfers the full-code result between sectors.
## Measured
- Both planted controls produced verified weight-six witnesses. The generic and polygon decisions matched at four and six on the original and control in both sectors. With the published support guiding branch order, ordinary pruning found verified weight-34 witnesses in X and Z.
## What did not work
- Unwrapped all cyclic reorderings and origins for the two trinomials, then divided by their polynomial gcd to construct syzygies. The best such verified operator weighed 56. Both published operators have weight 34.
## How to run the tools
- Run bash certify.sh code.json Z 32 (or X) for an exact cutoff decision. Supply QD_THREADS to control parallelism. Run python3 validate.py code.json answer.json for independent control and endpoint checks.
- Run python3 algebra_upper.py code.json Z to generate a polynomial candidate; pass its JSON support to kit verify.
## Limits
- Requires degree-three syndrome columns, weight-six check/stabilizer rows, and no same-side Tanner squares. Reads actual row sets and works with deleted stabilizer rows. The polynomial construction additionally expects two equal, jointly cyclic blocks with the syndrome rows in shift order.
