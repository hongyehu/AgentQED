## Recognise it by

- There are 576 qubits, 288 weight-six rows per sector, degree three per column and ranks 282/282. The code encodes 12 qubits.
- Index q=288b+12i+j with i modulo 24 and j modulo 12. The block offsets of X row zero are (0,2),(0,7),(21,0) and (0,9),(13,0),(14,0). Every row is a translate. Z negates and swaps the offset sets.
- Coordinate translations of orders 24 and 12 give two qubit orbits. Swapping blocks and negating both coordinates exchanges the full generator sets.
- Either i+j or i-j modulo three gives three disjoint covering classes of 96 checks per side. Each Tanner graph has 576 hexagons and no squares. Same-side intersections have size at most one and cross intersections have size zero or two.

## What worked

- The exact distance is 28 in both sectors. The literature supplied the number 32 without a support. An order-four translation by (6,9) gives a weight-32 Z witness from eight orbits. An unguided polygon search found a weight-28 logical.
- A second construction uses two one-block strips. For Z keep block-zero rows with i=0,3,6,9,12 and block-one columns with j=0 modulo three. Binary elimination gives a 20-dimensional restricted kernel. Enumerating its combinations finds a weight-28 logical. Swap strip roles for X. The constructor reads the orientation from the syndrome offsets.
- Started with the polygon solver, torus loader and independent generic checker from 0031_code26, and the periodic constructor and covering check from 0024_code20. Added strip_upper.py as a faster positive shortcut at the actual minimum. The polygon exclusion algorithm needed no changes.
- Pair the three incidences of each selected qubit across even checks to form a simple cubic graph. Distinct neighbors follow from absence of Tanner squares. A cycle gives a nonbacktracking closed Tanner walk, which contains a Tanner cycle no longer than the walk.
- At cutoff 27 only weights through 26 matter by parity. A cubic graph of girth eight needs at least 30 vertices by the Moore bound. Enumerate a shortest Tanner polygon of at most seven qubits. It has no chord that would give a shorter polygon.
- Verified free translations fix one polygon vertex and deduplicate seeds. Distance back to the root bounds extensions of a polygon path. During completion, reject additions that form a shorter Tanner cycle, since every shortest polygon orbit is visited.
- Minimize weight and then first-block weight. If adding a supplied stabilizer improves this ordered pair, exclude that overlap. A minimum logical cannot properly contain a nonempty zero-syndrome subset, as it or the complement would be a smaller logical.
- Branch at an odd check by its first included available qubit. Pack odd parity equations with disjoint available columns, each requiring a distinct added qubit. Adding even rows can cancel columns already charged. Six-bit row masks and per-support adjacency bits implement these tests.
- At zero syndrome test GF(2) membership against the stabilizers actually supplied. Both planted controls and direct runs in both sectors passed independently.

## Measured

- On the original and both controls, generic and polygon searches agreed at cutoffs four and six. Both controls produced a verified weight-six logical. With a verified witness guiding branch order only, the polygon solver also found weight 28 in both sectors.

## What did not work

- Keeping just one block gives three 96-qubit components per block. Each component's lightest nontrivial word weighs 36. The periodic weight-32 construction improves this, but the minimum requires a different search.

## How to run the tools

- Run `python3 geometry.py code.json` to verify the torus, both coverings, exchange and hexagon counts.
- Run `bash certify.sh code.json Z 27` for exclusion or `bash certify.sh code.json Z 28` for a witness. Substitute X or the path to a planted control. Set QD_THREADS to choose the thread count.
- Run `python3 validate.py code.json answer.json` to regenerate both controls, compare generic and polygon verdicts, check the exchange and exercise the positive polygon cutoff.
- Run `python3 orbit_upper.py code.json Z 32 > periodic.json` and `kit verify code.json --sector Z --support @periodic.json` for the periodic construction.

## Limits

- The polygon implementation expects degree-three syndrome columns, six distinct qubits per generator and no Tanner squares. It uses only translations preserving the supplied generators and reads both matrices anew. The preparation script falls back to identity when no ordered torus presentation fits.
- Strip enumeration tries kernel dimensions up to 20 and requires coordinate periods divisible by three. Its failure has no role in exclusion. The orbit search and strip search are optional witness constructions.
