# Completeness of the polygon certificate

A minimum nontrivial kernel support has no nonempty proper kernel subset. Such a subset would itself be logical, or removing it would yield a lighter representative. A minimum logical also contains at most six of the twelve qubits of each supplied opposite-type stabilizer, since adding that generator otherwise shortens the representative.

## Choosing a seed

Pair all selected qubits at each occupied check. Every qubit gets one neighbour in each of three classes. The absence of repeated same-side intersections makes this a simple cubic graph. Traversing one of its cycles gives a nonbacktracking closed Tanner walk, which contains a simple Tanner cycle. A shortest Tanner cycle of the support is chordless. The cubic tree bound and the trace argument below show that through weight 22 the search need only seed polygons with at most six qubits.

The program enumerates the two directions around a polygon once by ordering its two neighbours at the anchor. It anchors the least qubit orbit represented in the polygon. The free simultaneous permutation used for this step is verified on the actual checks and stabilizers, including any deleted-generator input. Distances in the full qubit adjacency graph lower-bound the length of the return path to the anchor.

## Completing a seed

Write S for a partial support, g for the chosen polygon length in qubits, and R for the remaining weight budget. Follow a minimum logical whose shortest polygon is this seed.

- A new qubit joining two incident rows already connected by a sufficiently short path creates a polygon shorter than g. The shortest old path between the two neighbour sets has no internal use of its endpoint rows, since that would shorten the path further.
- At a check of final occupied degree h, tree levels through Tanner distance strictly less than g contain at least h(1+2+...+2^(floor(g/2)-1)) different qubits. They are distinct by girth, each new variable has two onward checks, and each occupied check has at least one onward variable. The final degree must be even. Reaching its resulting capacity forbids all further qubits at that check.
- Each added qubit hits one check per covering class. More than R odd checks in any class precludes completion.
- If there are m odd checks and e pairs of them intersect in an available qubit, at least m-e additional qubits are necessary. A qubit incident to h odd checks saves at most h-1 units and contributes at least h-1 such pairs whenever h is positive.
- A residual row equation with odd right-hand side requires at least one more chosen qubit in its available support. Equations on disjoint available supports give additive lower bounds.
- The recursive cut construction adds even rows to an odd root row. For each previously reserved qubit, it adds an adjacent even equation that retains that qubit and cancels every other reserved qubit in the added equation. Induction on the recursion depth shows that the root sum has no previously reserved qubit. Reserving a superset of its support is conservative.
- If R disjoint odd equations have been packed, all further qubits must be in their union. If the packing exceeds R the branch is impossible.
- Otherwise choose an odd row and branch on the first available qubit used to repair it. Excluding earlier siblings partitions possible completions. The search stops at closure and tests the selected support against the supplied stabilizer span by binary Gaussian elimination.

A complete negative search through an even cutoff W in both sectors proves d≥W+2, since every qubit belongs exactly once to a covering class. For a positive result the reported physical support is separately checked with kit verify.

## Maximum necessary seed length

Pair the selected qubits arbitrarily at each even syndrome row. Each qubit has one paired neighbour in each of three classes. Two qubits cannot share two rows, so the pairing produces a simple cubic graph. Its cycles map to nonbacktracking closed walks in the Tanner graph of the support, so a cycle of length g yields a Tanner polygon with at most g qubits. A shortest Tanner polygon is chordless.

The cubic tree bound is 1+3(2^h-1) vertices for girth 2h+1 and 2(2^h-1) for girth 2h. The counts come from disjoint tree levels around a vertex, or around the endpoints of an edge. Thus at weight at most 20 one only needs polygons through six qubits.

At weight 22, girth at least seven would attain the odd tree bound with equality. In such a component each vertex sees all 22 vertices through the unique nonbacktracking walks of lengths zero through three. With A the adjacency matrix and J the all-ones matrix, summing their matrices gives I+A+(A²−3I)+(A³−5A)=J. Thus the 21 eigenvalues perpendicular to the constant vector satisfy x³+x²−4x−2=0. This monic cubic has no rational root among ±1,±2, so these eigenvalues occur in seven copies of its full root multiset. Their sum is −7. Including the constant eigenvalue 3 gives trace −4, whereas A has zero diagonal. This rules out girth seven and bounds the necessary polygon length by six through weight 22.

## Completed runs

The 48-thread cutoff-22 search visited 3,920,611,518 nodes in X and 4,823,380,911 in Z. Both returned EXCLUDED. Both full-modulus, origin-zero minors attain the even lower bound. Their block sets are {0,1,2,3} in X and {6,7,8,9} in Z. Independent kit verification therefore gives d_X=d_Z=d=24. The supports are in evidence/sector_witnesses.json and the Z witness is also in answer.json.
