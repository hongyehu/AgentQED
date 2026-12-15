## Recognise it by
- There are two 392-qubit blocks and 392 weight-six rows per sector. Each matrix has rank 380 and column degree three. The code encodes 24 qubits. Six does not divide 784, so no disjoint check class covers all qubits.
- Write q=392b+14i+j with i modulo 28 and j modulo 14. In X row zero the first block offsets are (0,6),(0,8),(26,0) and the second block offsets are (0,7),(9,0),(20,0). Both coordinate translations preserve the exact rows.
- Z rows negate and swap the offsets. Block swap with coordinate negation exchanges both presentations. Kit found generator orders 2,14,28 and two qubit orbits. There are 784 Tanner hexagons per side, no squares and only zero or two qubits in a cross-side intersection.

## What worked
- Starting point was library 0024_code20. Its torus detector, polygon search and independent generic check apply directly. Replaced its three-color shape test by degree/divisibility checks and used a single-block kernel construction for the upper bound and as the certifier’s positive shortcut.
- Keep one qubit block and split its Tanner graph into components. Eliminate the syndrome columns of each component over GF(2), enumerate kernel combinations by Gray code, and test against the actual full stabilizer span.
- In Z, block 1 has seven components of 56 qubits. Each has a six-dimensional kernel with 28 nontrivial words of weight 24 and 35 of weight 32. Any exhibited weight-24 word gives the upper bound. The opposite pure block has four 98-qubit components with minimum nontrivial weight 48.
- The full syndrome has even support weight because the sum of the check rows is all ones. Pairing incidences at each occupied check gives a simple cubic graph on the support. The Moore bound forces a shortest Tanner polygon of at most seven qubits at weight 22.
- Enumerate chordless polygons within this limit, reducing by verified translation orbits. Distance back to the anchor bounds how far a path can extend. Reject a completion vertex creating a shorter polygon, since an orbit of every shortest polygon is searched.
- Minimize total weight and then first-block weight. Any intersection with a stabilizer whose addition improves this pair is forbidden. A proper undetectable subset is either a smaller logical or removable.
- At an odd check, split completions by the first available qubit they include. Every disjoint residual odd equation needs another qubit. Adding even check rows can cancel already charged columns to create another disjoint odd equation.
- Use bit masks for incidences and exact Gaussian elimination against the supplied stabilizers at closure. Validate every translation on both supplied row sets, including on controls.

## Measured
- At cutoff 23 the effective largest even weight is 22. Of 1,394 polygon orbits, 945 passed the initial stabilizer restrictions. The X replay independently excluded cutoff 23 in 48,973 nodes. Both exclusions and the verified weight-24 witnesses give d_X=d_Z=24.
- The polygon and generic searches agreed at four and six in both sectors on the original and planted controls. Both control witnesses had verified weight six. The polygon search also returned a verified weight-24 witness in each original sector.

## How to run the tools
- Run `python3 geometry.py code.json` to verify the coordinate model, exact exchange and hexagon counts.
- Run `python3 local_upper.py code.json Z > pure.json`, then `kit verify code.json --sector Z --support @pure.json`.
- Run `bash certify.sh code.json Z 23` to reproduce the exclusion, or use X. Cutoff 24 gives a witness.
- Run `python3 validate.py code.json answer.json` for both planted controls, independent generic comparisons, exchange checks and positive polygon searches.

## Limits
- The polygon search expects weight-six rows, degree-three syndrome columns and no syndrome-side Tanner squares. It reads the actual stabilizer rows. Torus reductions require simultaneous free translations of equal blocks and fall back to identity if the periodic ordering fails.
- The one-block witness construction skips components with kernel dimension above 22. Its failure to find a witness has no role in the lower bound.
