## Recognise it by
- The 720-qubit CSS code has 360 weight-nine rows per side, ranks 357 each and six logical qubits. Qubit 120a+20b+t is grid cell (a,b), with 0 <= a,b < 6 and 0 <= t < 20.
- Rows 180l+20j+t at fixed l,t, for j=0,...,8, check one 6 by 6 patch. The twenty patches in each of two layers partition the qubits. No class of individual checks covers all qubits exactly once.
- Hx uses fibre t in layer zero and L_a(R_b(t)) in layer one. Hz uses R_b(t) and L_a(t). The two families commute and each generates a regular group of order twenty. The joint Tanner graph has only the identity automorphism. Both sectors were searched.
- Same-side row intersections reach three. Opposite rows meet in zero or two places. Hx and Hz have 2,322 and 2,316 Tanner four-cycles. Both have odd-weight kernel words.

## What worked
- Exact result d_X=d_Z=d=30. One-sided shortening to five to seven patches, binary kernel elimination and weight-reducing additions produced a weight-30 X logical; kit verified it.
- The 36 local nine-bit columns are distinct and nonzero. Every active patch therefore costs at least three physical qubits. A support of weight <=29 uses at most nine patches in each layer.
- Greedily cover all 167,960 nine-subsets of twenty patches by 27,167 ten-patch blocks. Mark each covered subset and assert the full subset count. Every candidate support lies in an intersection of two covering blocks.
- Fix the first-layer block. For each second-layer patch, eliminate its restricted columns to get its whole local kernel. Add these local bases in a trie of second-layer blocks, eliminating on the first-layer syndrome. Roll back pivots when leaving a prefix.
- Compute dual logical evaluations using ker(stabilizer matrix) modulo the syndrome rows. Split every shortened kernel by these evaluations. A nonzero label identifies exactly a logical word.
- Within each affine logical class, coordinates outside the remaining stabilizer union are final. Their weight lower-bounds the branch. Carry the physical word in a 512-bit register.
- For expensive classes, change stabilizer basis so only one direction toggles a largest group of coordinates with identical coefficient columns. Trying both values freezes this group without losing a word. This removed large runtime outliers.
- The large-dimension alternative sectionally eliminates generators by patch. Projected coset minima on disjoint future patches add to a lower bound. The lower-bound proof is in proof.md.
- Library 0028_code23 supplied generic.py for independent validation. Its layer idea motivated the decomposition, but its private/shared-block search does not apply to these tensor patches.

## Measured
- Independent generic checks agreed at cutoffs four and five for both original and both planted sector inputs. Each weight-nine planted witness and both sector cutoff-30 endpoints passed kit verify.

## What did not work
- A single grid row or column gave a weight-48 logical. Collections of patches provided a shorter restriction.
- Direct affine enumeration suffered severe outliers even on small intersections; invoking the full sectional decoder after only 200 cheap branches was also slow. The identical-coordinate basis change worked at a 32,768-node threshold.

## How to run the tools
- Run bash certify.sh code.json X 29 and bash certify.sh code.json Z 29 to reproduce the exclusions. Use cutoff 30 for either sector endpoint. QD_THREADS controls the thread count.
- Run python3 upper.py code.json X 30 to reproduce and verify the independently constructed witness. Run python3 geometry.py code.json to reproduce the fibre identities, coverage tests, cycles and automorphism counts.
- From the tools directory with code.json and answer.json present, run python3 audit.py code.json for the planted, reference and endpoint checks.

## Limits
- The loader expects the 18 equal row groups and verifies both patch partitions and all local columns on the supplied syndrome matrix. Stabilizer rows may be removed; the dual logical tests are rebuilt each time.
- The packed path uses at most twenty patches per shore, fourteen first-layer patches per covering block, 64 logical evaluations and AVX-512 vector popcount. The Python wide-cutoff fallback uses unrestricted integers.
