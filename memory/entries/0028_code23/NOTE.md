## Recognise it by

- This [[1200,240,20]] code has 480 independent weight-nine generators per side. Each side has 960 degree-three qubits and 240 degree-six qubits. Nine does not divide 1200, ruling out a disjoint covering class. Both Tanner graphs have 824 squares and 2,392 hexagons.
- Write q=240b+t. Blocks 0 through 3 form a two-by-two array of private qubits and block 4 is shared. X rows split into two layers of 240 on blocks (0,2,4) and (1,3,4). Z rows use (0,1,4) and (2,3,4).
- Each layer reads three positions per participating block. Within either sector the two private-block maps repeat across layers. One private matrix has rank 208, the other is identity plus adjacency of twelve 20-cycles and has a weight-13 inverse column everywhere.
- The simultaneous permutation t -> t+60 mod 240 has 300 orbits. Bliss found a group of order four preserving the displayed checks and no sector exchange of those generators. The isolated private graph has a group of order 240 acting transitively on each qubit block.

## What worked

- Both sector distances equal 20. The first improved upper construction selected up to five positions in the first private block, including position zero, and solved the invertible companion block by XORing inverse images. The best X support used five selected bits plus fifteen companion bits. All reported witnesses passed kit verify.
- For the pure lower bound, the private layers have disjoint syndromes and identical check matrices. Restricting the actual stabilizer rows to the complement of the first private layer preserves rank, so every nonempty private kernel word copied to that layer is logical. The companion matrix is invertible, so a pure word contains a first-block bit. Use the verified private-graph permutations to normalize its root.
- For a mixed word let a,b be its two private weights and y its shared weight. The projected costs 2a+y and 2b+y average to a+b+y. Enumerate both possible cheap layers through the physical cutoff. This works without an X/Z exchange.
- The cheap projection belongs to a 240-check ternary-incidence binary kernel on 720 qubits. Partition any nonempty kernel word into disjoint inclusion-minimal closed subsets by repeatedly taking one and subtracting it. A pure private subset is impossible below the completed pure minimum. Every remaining piece has a shared bit.
- Anchor a shared bit of least residue modulo the valid shift step. Generate a piece by choosing an incident qubit at an odd check and excluding earlier siblings. Every inclusion-minimal piece has a branch because its proper prefixes have nonzero syndrome. Restore all shifts and deduplicate supports. Extra nonminimal pieces only add work.
- An odd check r has price min_q cost(q)/h(q) over available incident q, where h(q) is the number of current odd checks it hits. The total price charged to any completion qubit is at most its cost. Sum prices in sixths and prune above the remaining budget.
- A minimum logical meets each supplied stabilizer in at most half its positions, because toggling a strict majority shortens a representative of the same logical. Apply this to projected subsets and their unions, checking only the rows present in the input.
- Try all disjoint unions of pieces of affordable combined cost. Their shared support prescribes the entire remaining private syndrome. Solve it directly on the opposite six-entry private rows. At zero syndrome reduce the physical word against the full supplied stabilizer basis. Stopping there is safe because any nonempty extra private kernel word exceeds the cutoff after pure exclusion.
- Use short arrays of three check IDs, nine-entry rows, mutable odd-position lists, incident stabilizer counters and OpenMP over root cases and joins. Restore the actual symmetry orbit only after checking preservation of both input row sets.
- Cases 0010_code8 and 0011_code9 suggested splitting a product into slices and were the source of the independent generic.py. Their cyclic-cell enumeration was replaced by the cheaper-layer inequality and disjoint-piece assembly.

## Measured

- Both planted weight-nine controls produced kit-verified witnesses. The generic search agreed at cutoffs 3 and 5 on both full and both control matrices. The certificate found independent pure weight-20 endpoints in both sectors and kit verified both.
- A verified weight-20 Z support is [0,37,53,65,69,104,105,108,168,233,499,559,603,616,619,634,635,648,653,679].

## What did not work

- The isolated private group has many symmetries that are absent in the full code. Short cyclically invariant pure words tested using orders at least three did not improve the supplied weight 40 in the orbit search. Anchored systematic encoding recovered 20 directly.

## How to run the tools

- Run `bash certify.sh code.json X 19` and `bash certify.sh code.json Z 19` for the exclusions. Change the cutoff to 20 to find and print a witness in either sector. QD_THREADS sets the OpenMP worker count.
- Run `python3 pure_upper.py code.json` to build the five-bit systematic candidates and verify them. Run `python3 validate.py code.json 20` from the directory containing the tools to regenerate the controls and repeat the cross-checks and endpoint checks.

## Limits

- The proof loader expects five equal blocks of size at most 240, two layers of the same size, degree-three cell columns, nine-entry syndrome rows and identical six-entry private rows after relabeling. It rebuilds and checks the private symmetry, rank and stabilizer properties. Stabilizer deletions are supported.
- The root and piece searches are exact within those assumptions. The separate upper heuristic uses size 240 and an anchor in the first block. The published distance bounds are not inputs to the proof.
