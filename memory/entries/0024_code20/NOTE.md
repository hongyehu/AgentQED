## Recognise it by

- Two blocks on a 12 by 36 torus, with q=432b+36i+j. The 432 weight-six checks on each side have rank 430 and column degree three. There are four logical qubits.
- The first X check uses A={(0,21),(0,23),(7,0)} and B={(0,1),(2,0),(3,0)}. All rows translate the first, and Z uses (−B,−A). Coordinate translations have orders 12 and 36. Swapping blocks and negating coordinates exchanges the sectors.
- Rows of each i+j modulo three form a perfect disjoint covering class. Same-side overlaps are at most one, opposite-side overlaps are zero or two, and each Tanner graph has 864 hexagons.

## What worked

- Started from the data-derived polygon solver and periodic upper search in 0023_code19. The order-four translation (3,18) gives a weight-40 Z witness from orbit representatives 0,21,32,34,45,94,96,504,519,538. The full lift and an X witness both pass kit verify.
- Pair selected qubits at each even check to obtain a simple cubic graph. The Moore bound forces a short Tanner polygon, so only shortest chordless polygon seeds need enumeration.
- Anchor one vertex per translation orbit using only translations verified on the input. Full graph distance bounds the remaining steps back to the root. Reject extensions that form a shorter polygon.
- A minimum logical minimizing first-block weight meets no stabilizer in over half, or in exactly half with a first-block majority. A proper kernel subset is smaller logical or can be removed.
- Branch on the first possible addition to an odd check. Disjoint residual odd equations require distinct remaining qubits. Adding even equations can cancel previously charged columns to obtain more disjoint residual equations. Use GF(2) elimination on the supplied stabilizers at closure.

## Measured

- The node growth factors per two weights, averaged over consecutive four-weight steps, were 4.54x, 4.65x, 4.88x.
- At cutoff 39 the effective weight is 38 by parity. A cubic graph of girth nine needs at least 46 vertices. There were 10,055 shortest-polygon seed orbits of length up to eight, with 6,841 admitted. Exclusion plus the sector exchange proves d_X=d_Z=40.
- For each sector, the polygon and generic searches agreed on cutoffs four and six on both the original and planted control. Both found verified weight-six control witnesses. The polygon search reached independently verified weight-40 logicals using a candidate only to order its branches.

## What did not work

- Pure-block kernels give nontrivial weights of at least 108. A periodic orbit search through 38 returned no witness. The greedy coloring from kit misses all three covers.

## How to run the tools

- Run python geometry.py code.json to verify the torus, exchange, covering classes and hexagon counts.
- Run python orbit_upper.py code.json Z 40 > periodic.json and kit verify code.json --sector Z --support @periodic.json.
- Run bash certify.sh code.json Z 39. This reproduces the exclusion. X and appropriate planted controls are supported.
- Run python validate.py code.json answer.json for planted controls, generic cross-checks and witness-cutoff tests.

## Limits

- The polygon search requires degree-three columns, weight-six rows and no Tanner squares on the syndrome side. Torus deduplication assumes a free translation group and verifies its action on both supplied row sets. The geometry script checks the i+j coloring specific to this instance. The positive shortcut tries at most ten quotient qubits per cyclic subgroup.
