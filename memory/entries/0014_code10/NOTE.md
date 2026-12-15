## Recognise it by

- 10,240 qubits, ranks 3,066 in both sectors, 4,108 logical qubits, 3,072 checks of weight ten per side and column degree three. Each successive group of 1,024 checks covers every qubit once.
- Same-side rows meet at most once. Opposite rows meet in zero or two qubits. Both Tanner girths are eight, with 31,104 eight-cycles in hx and 30,528 in hz. Search both sectors.
- Index q=64(80h+5g+j)+t with h=0,1, g=0..15, j=0..4, t=0..63. Every (h,j) type occurs once per row. Each incident base check has label g XOR a type/class constant and a fibre-dependent time offset. A common order-64 time shift has 160 qubit orbits.
- All three two-class graphs on each side are connected. Case 0003_code2 used eight connected components as grid slices.

## What worked

- Start with 0009_code7's polygon.cpp and prep_cert.py and 0003_code2's independent generic.cpp. Adapt four incident checks to three, the Moore bound to cubic graphs and the three covering-class tests to this presentation. Regenerate row-space tests and the actual symmetry for each input.
- In a kernel support, pair its qubits at every syndrome row. For a simple cubic graph the girth lower bounds on its order are M(2r)=2(2^r−1) and M(2r+1)=1+3(2^r−1). At weight at most 30 its shortest cycle has length at most eight. Its cycle yields a Tanner cycle of no greater qubit length, including when a check recurs. A shortest Tanner cycle is chordless.
- Enumerate every possible shortest polygon modulo the verified simultaneous shift. Branch at an odd check on its first included available qubit. Stop at a closed subset because a minimum logical cannot contain a proper nonempty closed subset. Test closures by GF(2) echelon reduction.
- For a g-polygon root, reject extensions forming a shorter Tanner cycle. Packed adjacency masks on the selected qubits bound the distance between two prospective neighbors. A minimum representative minimizes (weight, first-half weight), so reject a stabilizer flip that improves that pair.
- Pack disjoint odd parity cuts. Each requires a different remaining qubit. To charge a row again, XOR even neighboring rows to cancel every already charged column. Recursive cancellation preserves odd parity. Reserving a superset of the cut’s columns preserves disjointness.
- The covering class forces even weight, so exclusion through an even W proves d>=W+2. Pair-type restrictions reduce all rows to equality constraints between two qubits. Each connected component is a candidate support, checked against the supplied stabilizer span.
- Stream one orientation of each polygon from an anchored minimum fibre. Ties between minimum-fibre vertices use a translated traversal comparison. OpenMP distributes first edges and each thread retains its own recursion state.
- If a row meets a putative word in at least three qubits it needs at least four. With shortest polygon g>=6, expansion from that row forces 4+8+16 distinct qubits. At g>=7 there are also 32 distinct outward rows, costing at least 11 further qubits. At g>=8 the next 32 qubits are distinct. Use the corresponding lower bounds to forbid a third hit.
- A chosen qubit changes at most one packed odd cut. Every newly odd incident row whose other qubits are uncharged requires a further qubit. These additional rows meet only in the chosen qubit.

## Measured

- The X and Z node counts each grew about 6.1 times from cutoff 24 to 26 and 6.2 times from 26 to 28. The certified distance is 32. Both planted controls yielded weight ten, all eight small-cutoff comparisons agreed, and both original sectors yielded verified endpoint witnesses at 32.
- The node growth from 28 to 30 was X 8.15×, Z 8.09×. The search implementation also changed at that step.

## How to run the tools

- Put the retained tools together. Run bash certify.sh code.json X 30 and repeat for Z. The last stdout line is the verdict. QD_THREADS sets the thread count. The wrapper supports small cutoffs and deleted stabilizer rows.
- To reproduce the checks, run python3 validate.py beside code.json. It generates both controls, verifies their witnesses with kit, compares the generic and polygon searches at cutoffs four and six, and verifies both endpoint witnesses.
- Run python3 structure_check.py code.json to verify the geometry and short-cycle counts. Run python3 pairs.py code.json Z 32 for the equality graphs. The separate python3 upper.py 8 enumerates base circuits and expects code.json and an existing answer.json.
- Run python3 core_endpoint.py code.json to test the polygon recursion itself at 32. Starting at a shortest polygon of each equality-graph witness and prioritizing its columns gives a kit-verified endpoint in both sectors.

## Limits

- The complete core validates three consecutive covering classes, weight-ten checks and stabilizers, and square-free syndrome incidence. It uses a fibre shift only after checking both supplied presentations. Missing stabilizer rows are allowed.
- The optional pair-type search assumes 160 ordered fibres. The auxiliary base scanner assumes length 64. The polygon implementation supports cutoffs below 510. For this code and its controls the pair search already returns a witness at 32.
