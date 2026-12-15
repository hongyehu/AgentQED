## Recognise it by

- 5,278 qubits, 1,911 independent checks of each type, dimension 1,456. Row weights 18/19 and column degrees 5/6/13. The fibre count equations have incompatible ranks 21 and 22 for a disjoint cover.
- q=91f+t with a row-major 7 by 7 U array followed by a 3 by 3 V array. Translation in t has order 91. Array transposition exchanges the presented sectors.
- The 21 groups of 91 checks are the cells (r,j). U column j and V row r give equal cyclic syndromes in each cell. The 3 by 7 matrix has three diagonal monomials and binomials everywhere else.
- Related library cases 0010_code8 and 0015_code11 have different array sizes. This run reused the slice event ordering, stabilizer tie-break, and generic cross-check and developed a cyclic linear erasure cover for the large pure factor.

## What worked

- A pure word decomposes into individually closed slices. At least one slice of a logical sum is logical. The V factor kernel is zero. The U factor has binary dimension 364.
- In one U factor check row, W selected symbols touch at most W occupied times, because each contributes at most two incidences and each occupied time has positive even degree.
- Use a binary cyclic selector code of dimension greater than W. Some nonzero selector vanishes on all occupied times by rank-nullity. Remove every symbol that meets a selected time, and solve the shortened factor exactly.
- Fix the least cyclic rotation of the first nonzero irreducible selector component. Circulant factor checks preserve candidate words; test all translations against the stabilizer span when that span lacks the shift symmetry.
- Degree-one peeling deletes forced zeros. GF(2) elimination gives the shortened kernel. For heavy erasures, divide surviving times into groups. One group contains at most floor(W/groups) occupied vertices; a checked covering of small subsets deletes additional times.
- In mixed searches enumerate the active U columns and V rows. A known opposite slice fixes an entire 91-bit mask. Three known U columns determine each V row up to a kernel of dimension at most five.
- Precompute translation-invariant filters for one/two cell syndromes of up to three symbols. Hash collisions only weaken floors. Minimum pairing cost for odd vertices is a lower bound, with monomial terminations where available.
- The sum of disjoint slice floors fits the budget. Branch on the least actual weighted slice event and propagate all competing floors. One unused incident edge is required at each odd position. On closure the next piece starts at its least unused symbol.
- A minimum representative minimizing U weight cannot improve by flipping an actual stabilizer. Check complete supports by elimination against the supplied stabilizer span.
- A selector kernel of dimension at least two contains a triple a,b,a+b. After solving easy masks, enumerate only triples of hard masks by translated-orbit XOR membership. Intersect the physical kernel supports of all three before elimination.
- If D=31 and a row touches exactly 30 times, the monomial fibre has weight at most 2(W-30). Check hard single masks under that cap. At 31 or more times the cap tightens to 2(W-31), so move to the next row.
- For three capped monomial fibres, average away fixed residue classes. Solve the resulting cyclic windows with sparse projection syndrome joins, preserving actual span tests.
- A period-13 weight-10 factor word lifted to 70. Incremental Gaussian elimination on a random time set and neighboring extensions found a nonperiodic weight-61 pure word. The cutoff-31 shortened-kernel searches exposed weight-60 and weight-58 words while measuring candidates above the exclusion cutoff. Every recorded upper bound passed kit verify.

- On a difficult shortened kernel, partition live times of a second check row into 2–5 groups. One group uses at most t=floor(W/groups) times. Enumerate its local selector space of dimension t+1, impose the erased coordinates as linear coefficient constraints, and finish each residual kernel.
- At W=31 an even monomial weight m>=4 implies at most 29 occupied times. For deferred planes, at most 28 times forces a third independent selector. Enumerate the remaining four members of that three-dimensional space by XOR membership. At exactly 29 times, m>=4 forces m=4.
- Monomial weight two implies at most 30 times and a single hard selector. For stubborn domains, share the remaining work with another row: its positive monomial weight also forces a selector, and its zero branch deletes the entire fibre. Cross-domain intersections use Boolean support masks, followed by full factor elimination.

## Measured

- At cutoff 31, all mixed cases, first-row monomial weight zero, and first-row monomial weight at least four finished. The unresolved first-row weight-two case has 818 shortened domains. Its row-one-positive branch intersects these against 6,048 hard masks and their translates. The full intersection pass exceeded the budget.

## What did not work

- Random erasures alone do not prove a lower bound. Using an unconditional recursive solver on every large primary kernel caused outliers. The plane proof can defer any unfinished primary kernel.
- Direct Gray enumeration of the full factor needs 2^364 words. The odd-weight stabilizers forbid an even-weight shortcut. A pure-factor calculation alone cannot exclude mixed logicals.

## How to run the tools

- bash certify.sh code.json Z 30. Repeat with X or a kit deletion control. QD_THREADS controls OpenMP parallelism.
- python3 validate.py code.json regenerates both controls, evaluates the core on planted positives, compares small cutoffs with generic.py and checks both upper endpoints.
- python3 geometry.py code.json checks the presentation. python3 prep.py code.json Z 0 sector.data prepares input for the standalone factor solvers.
- g++ -O3 -march=native -std=c++17 -fopenmp scout_tree.cpp -o scout_tree, then OMP_NUM_THREADS=48 ./scout_tree sector.data 140000 279110 64 produces scout.support. Verify it with kit before use.

## Limits

- The code checks the period-91 7/3-square presentation and supports deletion of stabilizer rows. The cyclic selector and affine solver depend on the validated factor. The random-socket heuristic in estimate.py estimates a first orbit around weight 49; it has no role in the bounds. Exclusion costs grow with cutoff.

Current run result: 31 <= d <= 58. The full-code weight-58 witness and its transpose passed kit. Both implanted weight-18 controls passed with and without positive proposals. The exact distance remains open.
