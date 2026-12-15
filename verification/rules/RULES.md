# Proved pruning rules

This is the catalogue of the lemmas behind the pruning rules that the agent wrote into its search programs for
code1–code30, with the Lean 4 theorems that prove them. It is the text version of `rules.json` in this folder.

## Orientation

**What is counted.** The agent's final programs for the thirty codes contain about 330 pruning rules. Each rule
was extracted from the program with its file and line, stated as a mathematical claim, reviewed by a separate
model, and its mathematical content proved in Lean 4. Many rules are the same statement used in different
programs, so they are grouped here into **28 lemmas, P1–P28**, in six sections:

| Section | Lemmas |
|---|---|
| Facts about the input (tested, not proved) | P1 |
| Choosing the target: normal forms | P2–P6 |
| Completeness of the enumeration | P7–P8 |
| Lower bounds on the qubits still needed | P9–P13 |
| Reformulations: enumerating special objects | P14–P21 |
| Covers and linear algebra | P22–P28 |

P2–P28 are proved in Lean. P1 is different: it lists the facts about the input file that the other lemmas
assume (`hx·hzᵀ = 0`, no repeated qubit in a row, the claimed structure). These are tested on every input file,
not proved; the Lean theorems listed under P1 only show that particular tests are sufficient. The paper's summary,
"approximately 330 rules supported by 28 formally verified lemmas", counts these 28 groups.

**Rule labels.** The individual rules are referred to by the labels of the review: `C6-R17` is rule 17 of the
program of code6, `G-R2` a rule of the generic search program shared by code3–code5, and `T…`, `N…`, `L…`, `H…` are
local numbers of statements and hypotheses within one review. `rules.json` (field `rule_ids`) lists which labels
each lemma covers, and `BY_CODE.md` lists them per code. A few rules are not assigned to a lemma: steps specific to
one construction (for example the cell decomposition of the lifted products, or the product and torus models of
code3–code5) and control flow; these are covered by the per-family Lean modules or are not lemmas at all.

**From a rule to its Lean theorem.**

1. Find the lemma: the section below, or the code's row in `BY_CODE.md`.
2. Under **Proved in Lean**, each theorem is given as `name` (`File.lean`). The file is
   `verification/lean/QEDVerify/File.lean`. Theorems of per-family files sit in a sub-namespace, for example
   `QEDVerify.Code06.monotone_majority`; search the file for the name. `LEAN_MODULES.md` says what each module
   covers.
3. **Test on the file / hypotheses** lists what the theorem assumes about the input. A program that uses the
   lemma must test these on the file it is given.
4. **What the proving found** says where the formal statement differs from the informal one (a missing
   hypothesis, a stronger form, a case the informal proof skipped). "The catalogue" or "the reviewer's statement"
   there refers to the independent review.
5. **Not covered by a theorem** says what remains outside Lean: usually the loops, tables and bit masks of the
   C++ programs. For those, the bound is backed by the verified checkers, not by these lemmas (see
   `../LEVELS.md`).

Program paths below are relative to the release root (`memory/entries/<entry>/tools/`; for code7,
`verification/rules/programs/code7/`, see `BY_CODE.md`). File names with line numbers such as `prep.py:50–51` refer
to the agent's programs in those folders.

## Three things to keep in mind

1. A lemma is proved under its hypotheses. "Test on the file" lists the ones that are facts about the
   input: nobody has checked them for a new code. Test them in the program, on the file it is given.
2. The proof is of the statement, not of a program. An implementation of a rule must be checked separately
   (planted controls, cross-check with a plain search, or a verified checker).
3. All normal-form rules (P2, P3, P5, P16, P25, P28) speak about one target, a fixed minimum-weight
   logical. Using several of them together needs one target that satisfies all of them.

## Facts about the input (tested, not proved)

### P1 — Input facts

**Statement.** The rules below assume facts about the check matrices: hx·hzᵀ = 0 over GF(2); no row lists a qubit twice and every entry is in range; and, per rule, structural facts (row and column weights, a class of checks partitions the qubits, a permutation is a symmetry or exchanges the sectors, the matrices have a product, lift or torus form). These are not theorems. They are tested on each input file.

**Use.** Put the tests in the program that certify.sh runs, at start-up, on whatever file it is given, and make a failed test either switch the rule off or stop with an error. certify.sh is also run on control files in which stabilizer rows are missing, so a fact that held on code.json can fail there. Test set equality of rows where a rule needs it (a permutation maps the row set of hx onto itself), not only inclusion.

**Status.** tested on each file, not proved.

**What the proving found** (paraphrased).
- Facts about the input that rules need and no program tested: hx·hzᵀ = 0 (stabilizer-majority rules on code1, code2, code6, code8, code9, code10) and, for code8, that transposing both fibre arrays exchanges the X and Z row sets (the X sector was never searched at weight 34). Both now checked on the input files by the independent input-fact test (verification/checkers/).
- hx·hzᵀ = 0, rows without repeats and in range: confirmed for all thirty input files by the independent input-fact test (verification/checkers/).
- C6-R1: H5 (commutation) is not checked by the pipeline; in Lean it is a hypothesis. Only the direction used for soundness is proved: the test of prep_cert.py:39 implies H3 (given H1, H2).
- (H8) for code11/code12: only the inclusion is asserted by the decisive commands; rows_eq_of_subset_of_card shows what is missing (a row count). (H9), the selector bank of code12 has dimension D = 31, is checked by no program. (H7) is not checked for code12.
- C23-R1: H7, H8, H9 are not asserted by the program (reviewer's finding).
- C24-R12 provenance: the binary of the decisive run had gmin = 4 hard-coded and did not run the hexagon test; H9 for the two inputs rests on the archived source and on scripts.
- C7: S7 (G ⊆ ker H) is not checked by prep_cert.py or the C++; the tie-break half being τ-invariant is not checked by the C++ (true because m divides n/2); step 56 being a unit mod 127 is not asserted.
- C1-R8: the runtime check covers one shift, the proof uses all its multiples (prep.py:50–51 tests σ^step only; shiftPerm_isAut_mul derives the multiples).

**Not covered by a theorem.** By design these facts are not proved but tested on each input file: by the agent's own scripts (prep.py, prep_cert.py, prepare.py, product.py, torus.py, ...) and independently for all thirty files by the input-fact test in verification/checkers/. In Lean they appear as hypotheses (e.g. the field S_le_K of Sector, IsProductModel / IsToricModel, MapsRows); the verified checkers re-test them with checkInput. The theorems listed only justify individual input tests.

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0004_code3/tools/`, `memory/entries/0005_code4/tools/`, `memory/entries/0006_code5/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0030_code25/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`, `memory/entries/0034_code29/tools/`, `memory/entries/0035_code30/tools/`

## Choosing the target: normal forms

### P2 — Closed subsets

**Statement.** A logical operator of minimum weight contains no proper nonempty subset with zero syndrome. So a search node whose selected set S has zero syndrome is a leaf: either S is a logical operator (decide with the row-space test) or no minimum-weight logical lies below it.

**Test on the file / hypotheses.**
- the object searched for is a logical operator of minimum weight (the target), not any logical of weight <= W

**Use.** Stop extending as soon as the syndrome vanishes. Do not combine with a rule that needs a different target unless one target satisfies both (see the symmetry normal form).

**Proved in Lean.** `IsMinLogical.eq_zero_or_eq_of_supp_subset` (Minimality.lean); `oddPos_nonempty_of_proper` (Code01.lean); `no_private_piece` (Code25.lean); `search_complete` (Code03.lean)

**What the proving found** (paraphrased).
- G-R5 is about a model and carries one extra hypothesis. search_complete assumes S ≤ kerOf H (stabilizers have zero syndrome, i.e. hx·hzᵀ = 0), because the shared closed-subset lemma is stated for a Sector, which bundles that inclusion. The reviewer's proof of G-R2 does not use it and generic.py does not check it.
- R16, first claim, needs T ≠ ∅: 'If O(T) = ∅ then T ∈ K and T = S by R6' uses R6, which requires a nonempty T; oddPos_nonempty_of_proper has it as a hypothesis.

**Not covered by a theorem.** Nothing beyond the program's test that the syndrome is zero (part of the search loops).

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P3 — Stabilizer majority

**Statement.** A minimum-weight logical v meets every stabilizer s (every sum of rows of the same-sector stabilizer matrix, in particular every generator row) in at most wt(s)/2 qubits; otherwise v + s is a lighter logical of the same class. If ties are broken by a secondary order (the weight on a fixed subset H, or lexicographic order), a target that meets s in exactly wt(s)/2 qubits also satisfies |v ∩ s ∩ H| <= |s ∩ H|/2. Monotone form: a node is discarded as soon as S together with the next qubit violates the inequality for some generator.

**Test on the file / hypotheses.**
- hx·hzᵀ = 0 (so that v + s still has zero syndrome); no earlier program tested this
- for the tie rule: the subset H used for tie-breaking is preserved by every symmetry used in the normal form

**Use.** Keep a counter per generator and discard on overflow. For Z-type logicals the stabilizers are the rows of hz; for X-type, the rows of hx.

**Proved in Lean.** `IsMinLogical.two_mul_inter_le` (Minimality.lean); `IsCostMin.block_tie` (Minimality.lean); `monotone_majority` (Code06.lean); `eq_zero_of_forbidden` (Code06.lean); `packed_majority` (Code08.lean); `pair_rule` (Code22.lean)

**What the proving found** (paraphrased).
- hx·hzᵀ = 0 (stabilizer-majority rules on code1, code2, code6, code8, code9, code10) was a fact about the input that rules need and no program tested; now checked by the independent input-fact test (verification/checkers/).
- C1-R7: Hypothesis hx·hzᵀ = 0 is the field S_le_K of Sector; on the input it is not checked by prep.py/fast.cpp (only by kit info).
- C8-R4, L4: (H6) can be relaxed from 31 to 32 U qubits per generator (packed_le). (H6) is not asserted by the program.
- C7-R5 (b) proved for a stabilizer of any weight (2|T| > wt g, or = wt g with more than half of g ∩ B); S7 and 'first half is τ-invariant' are hypotheses that the C++ does not check.
- C22-R16 stated for generator rows of any weight: 2u ≤ |a| + |b| − 2, and the tie case; for weight 6 this is u ≤ 5 and the tie at u = 5.

**Not covered by a theorem.** That the programs' tables and counters (blockRule, change, ban in cycles.cpp; search.cpp tables; ban counters under add/undo) implement the test is an implementation detail, not formalized.

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P4 — Even weight

**Statement.** If the all-ones vector is a sum of X-checks, every Z-type operator with zero syndrome has even weight, and excluding every weight <= W for even W proves d_Z >= W + 2. The all-ones vector is such a sum when a class of X-checks partitions the qubits, or when every qubit lies in an odd number of X-checks (then it is the sum of all of them). Variants: every undetectable set is a union of even cycles; all words of a slice have a common parity.

**Test on the file / hypotheses.**
- a class of X-checks partitions the qubits, or every qubit has odd column degree in hx: test on the file
- the same on the other side for X-type logicals

**Use.** Use it to skip odd weights and to gain one step at the end. It fails on a control file from which a row of the covering class was deleted, so test it on the file given.

**Proved in Lean.** `even_wt_of_ones_check` (Cuts.lean); `Sector.Excluded.succ_of_even` (Cuts.lean); `isCheck_ones_of_partition` (Code06.lean); `isCheck_ones_of_odd_cover` (Code06.lean); `even_card_inter_of_degree_parity` (Code11.lean); `common_parity` (Code08.lean)

**What the proving found** (paraphrased).
- C9-R14: 'A mixed word has weight ≥ 4' needs at least four slices in the odd case, where all slices are active (mixed_weight_ge_four). The common parity itself needs at least one U-slice and one V-slice. Both hold for code9 (nine slices); the catalogue leaves them implicit.
- C11-R4 / N9 proved in a stronger form that is also C12-R13 / N17: a zero-syndrome word has an even number of qubits on the set of odd-degree qubits; distinctness of the rows is not needed.
- code25 has no covering class, but its column degree is odd, so the sum of all checks is the all-ones vector; the verified checker check07g replaces the input test coverOK by coverOK || oddDegOK.
- C7-R18 checks the covering class at runtime in prep_cert.py:41–42.

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0004_code3/tools/`, `memory/entries/0006_code5/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0030_code25/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P5 — Symmetry normal form

**Statement.** If a group G of qubit permutations maps the row space of hx onto itself and the row space of hz onto itself, the image of a minimum-weight logical is one. So the target can be moved by an element of G such that a chosen feature of it (its least qubit, its least slice, its shortest polygon, its root pattern) is the least representative of its orbit, and the search enumerates one root per orbit.

**Test on the file / hypotheses.**
- each generator of G maps the set of rows of hx onto itself and the set of rows of hz onto itself: test set equality on the file
- G is nonempty and closed under composition (a group), and each symmetry acts on the rows through a permutation of the row indices
- if a secondary cost is used for tie-breaking, G preserves it

**Use.** One target must satisfy all the normal-form choices at once (closed subsets, majority with its tie-break, symmetry, shortest root). That composition is proved for the short-polygon search, with the hypotheses listed here; for a new combination, argue it: choose the target as the least element of one total order that every rule respects.

**Proved in Lean.** `exists_lexMin_normalized` (Symmetry.lean); `IsCostMin.permute` (Symmetry.lean); `exists_lexMin_rooted` (Code06.lean); `isAut_of_mapsRows` (Code06.lean); `exists_lexMin_translate_normal'` (Code08.lean); `exists_shift_anchored` (Code01.lean)

**What the proving found** (paraphrased).
- code6/code10 composition of the normal-form choices: two hypotheses were missing from the written argument (a nonempty symmetry set, and symmetries acting through a permutation of the rows); both follow from facts the programs check.
- Composition of the normal forms, code6/code10 (exists_lexMin_rooted): the symmetry set must be nonempty (the case 'weight above W' needs some element of G), and every symmetry must act on the rows through a permutation of the row indices (PermutesRows); the second follows from the set equality tested by the scripts under H1 and H3 (rows_injective_of_squareFree, permutesRows_of_mapsRows).
- The composition of the WLOG choices for code1/code2 needed a per-operator form of the shift: the shared Sector.exists_lexMin_normalized returns some least-cost logical in normal form, not a shift of the operator one started with; exists_shift_anchored and exists_shift_anchored_decomposition are stated for a given minimum logical.
- C8-R7 with C8-R4: the composition (exists_lexMin_translate_normal') needs the root slice to be a function of the slice weights alone (argument rootOf).
- C7-R4 (a) needs the set of translations closed under composition.

**Not covered by a theorem.** The canonical-form routines and root enumerations of the C++ (canonical in cycles.cpp, canonical() in search.cpp, polygons/makeSeeds, the BFS distance tables) are proved only for a Lean model (Reach/Emitted); that the code behaves like the model, that canonical returns a translate, and that the tables bound distances are hypotheses (hdist, hcanon, hRoots). C23-R10 normalisation by least residue and the code25 relabelling of the row order are not formalized. The verified checkers re-prove the enumeration for their own code (e.g. exists_autG_trQ in Check06v2Torus.lean for torus translations).

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P6 — Sector exchange

**Statement.** If a qubit permutation π maps the row space of hx onto that of hz and that of hz onto that of hx, then d_X = d_Z and only one sector needs to be searched. For lifted and bicycle codes π is a transposition of the fibre arrays; for products and tori a relabelling of cells.

**Test on the file / hypotheses.**
- π maps the row set of hx onto the row set of hz and the row set of hz onto the row set of hx: test both set equalities on the file (inclusion alone is not enough without a row count)
- hx·hzᵀ = 0

**Use.** State the exchange in answer.json's method. It does not survive on control files (rows are deleted from one side), so certify.sh must search the sector it is asked for.

**Proved in Lean.** `Excluded.of_exchange` (Symmetry.lean); `excluded_of_row_exchange` (Code06.lean); `excluded_exchange` (Code08.lean); `excluded_transport` (Code08.lean); `bound_of_relabelled` (Code03.lean); `check07_distance_exchange` (Check07Sound.lean)

**What the proving found** (paraphrased).
- For code8, that transposing both fibre arrays exchanges the X and Z row sets was never tested by a program (the X sector was never searched at weight 34); now checked on the input files.
- C8-R3: To state the X sector at all one needs hz·hxᵀ = 0, the transpose of (H5). It is a hypothesis of excluded_exchange. Its hypothesis (the two row-set equalities) is a fact about the input that the decisive command does not check.
- (H8): only the inclusion is asserted by the decisive commands; rows_eq_of_subset_of_card shows what is missing (a row count).
- C7-R19 stated with set equality of the row sets in both directions, as the script checks it.
- code6: the solver searched the X sector only to weight 32; its d_X ≥ 42 rests on the sector exchange (the verified checker later ran X at 40 directly).

**Not covered by a theorem.** The scripts test the concrete permutation at runtime (record.py and, for code7, validate.py:10–12). Lean proves the code4 duality and the code3/5 transpose relabelling (toric_lower_bound_X, tauN_val).

**Programs that use it:** `memory/entries/0004_code3/tools/`, `memory/entries/0005_code4/tools/`, `memory/entries/0006_code5/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

## Completeness of the enumeration

### P7 — Growth along an odd check

**Statement.** Let S be the selected qubits, B the banned ones and A the rest. A check is odd if it meets S in an odd number of qubits. Every zero-syndrome set that contains S and avoids B contains an available qubit of every odd check. Branching on the available qubits q_1..q_t of one odd check, the j-th child selecting q_j and banning q_1..q_{j-1}, reaches every such set.

**Use.** This is the generic enumeration; choose the odd check with the fewest available qubits. An odd check with no available qubit kills the node.

**Proved in Lean.** `exists_new_qubit_of_odd_check` (Cuts.lean); `exists_first_candidate` (Cuts.lean); `exists_child` (Code01.lean); `listing_complete` (Code08.lean); `visit_complete` (Code03.lean)

**What the proving found** (paraphrased).
- C8-R10, L14: Lean proves the inclusion that completeness needs: every solution is emitted (listing_complete). The reverse inclusion is not a property of the program. 'Exactly once' was not formalized; it affects only the running time. The hypothesis w ⊆ ban is not needed, and neither is the order of the extension loop.

**Not covered by a theorem.** 'Generates every support at most once' is not formalized. The completeness of the whole growth phase as one theorem needs a model of grow and is not formalized for the solvers' programs (proved for the verified checkers and for the models of code1/2 two-slice search, code3/5 generic search and code8/9 listing).

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P8 — Row-space test

**Statement.** A set S with zero syndrome on hx is a nontrivial Z-type logical iff it is not in the row space of hz. Decide it by Gaussian elimination against an echelon basis of the rows of hz, or by a precomputed linear functional (label) that vanishes exactly on that row space.

**Test on the file / hypotheses.**
- the echelon basis or the label is built from the stabilizer rows of the file given

**Use.** Needed at every leaf. A hashed label is not a proof of membership: confirm by exact reduction.

**Proved in Lean.** `lowest_coord_mem_pivots` (Code06.lean); `rowspace_test` (Code06.lean); `candidate_correct` (Code01.lean); `nontrivial_iff_notMem_span` (Code07.lean); `mem_of_reduces_to_zero` (Code08.lean); `label_sound` (Check29Sound.lean)

**What the proving found** (paraphrased).
- C6-R3 (T13): the criterion is stated for a set of pivots Piv and vectors b p with lowest coordinate p; that the program's echelon has this shape is not formalized.
- C29-R7 replaced in the checker: labelOK runs the elimination on all n rows once and reduces every output to zero by an echelon basis of the stabilizer rows. Only 'kernel and label zero ⇒ stabilizer' is needed, and no property of the labels is assumed (instead of the dimension count H4).

**Not covered by a theorem.** The Gaussian-elimination loops themselves (fast.cpp, cycles.cpp, search.cpp, Linear::build, 64-bit packing) and the tag map of code25's prepare.py (C25-R7) are not formalized; only the criterion is proved.

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0008_code6/tools/`, `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0030_code25/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`, `memory/entries/0034_code29/tools/`, `memory/entries/0035_code30/tools/`

## Lower bounds on the qubits still needed

### P9 — Counting bound

**Statement.** If every qubit lies in at most c X-checks, one more qubit changes the parity of at most c checks, so a node with o odd checks needs at least ceil(o/c) more qubits. Class refinement: if the checks fall into classes that each partition the qubits, a new qubit flips at most one check per class, so at least as many qubits are needed as the largest number of odd checks in one class.

**Test on the file / hypotheses.**
- c is the maximum column degree of hx computed from the file
- for the refinement: the checks of a class are pairwise disjoint (only the odd rows of the class need to be)

**Use.** Discard a node when |S| plus the bound exceeds the cutoff. Cheap; use it at every node.

**Proved in Lean.** `card_odd_checks_le` (Code06.lean); `card_add_card_odd_class_le` (Code06.lean); `class_bound` (Code07.lean); `class_count_le` (Code01.lean); `card_odd_le_three_mul` (Code25.lean); `shared_savings` (Code07.lean)

**What the proving found** (paraphrased).
- R8 needs only that the odd rows of the class are pairwise disjoint.
- R11–R13 use only the evenness of the one vertex class.

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`, `memory/entries/0008_code6/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P10 — Disjoint odd cuts

**Statement.** A cut is a sum of X-checks. If r_1..r_t are cuts, each meeting S in an odd number of qubits, and the sets supp(r_i) ∩ A are pairwise disjoint, every completion adds at least t qubits. Cleaning: adding an even check to a cut keeps it odd and can remove an overlap with another cut. Peeling: a cut whose available part has shrunk to one qubit forces that qubit.

**Test on the file / hypotheses.**
- each cut used is a sum of rows of hx (verify it, however it was found)

**Use.** Stronger than the counting bound when odd checks overlap. The cut finder may be heuristic; the three conditions (sum of checks, odd on S, disjoint on A) must be checked exactly for the cuts that are used.

**Proved in Lean.** `card_add_card_le_wt_of_disjoint_odd_cuts` (Cuts.lean); `Packed.card_le` (Code06.lean); `Clean.cut` (Code06.lean); `Packed.child_budget` (Code06.lean); `erasureCut_isOddCut` (Code07.lean); `packed_tight` (Code24.lean)

**What the proving found** (paraphrased).
- code7 peeling rule: the reviewer's parity argument was incomplete; the Lean proof uses a different invariant.
- C6-R17 (T10): the catalogue's T10 assumes x ∈ c ∩ Ch for the incoming column; only x ∈ c is needed. Packed allows the charged set Ch to be larger than the union of the cut sets.
- C10-R18 (T12): the correction term is [q ∈ Ch], which is at least [q ∈ ⋃ D_i]; the program's test t + x − [q ∈ Ch] < left follows.

**Not covered by a theorem.** That clean builds such a tree, its limits (cap of 100) and the fail cache only abandon cuts, and the queue handling of peeling are implementation details, not formalized (the verified checkers verify every cut the oracle proposes).

**Programs that use it:** `memory/entries/0008_code6/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P11 — Weighted covering bounds

**Statement.** Let O be the odd checks and give each available qubit q a cost. If every completion must meet every check of O, its cost is at least the sum over r in O of the minimum over q in r ∩ A of cost(q)/h(q), where h(q) is the number of checks of O through q. With unit costs and e pairs of odd checks that share an available qubit, at least |O| - e qubits are needed (clash bound).

**Test on the file / hypotheses.**
- h(q) is counted over the odd checks only; costs are nonnegative

**Use.** Useful when column degrees are mixed, where the counting bound with the maximum degree is weak.

**Proved in Lean.** `price_bound` (Code25.lean); `clash_bound` (Code24.lean); `card_le_card_image_add_clash` (Code24.lean)

**What the proving found** (paraphrased).
- C24-R16: H3 is not a hypothesis of clash_bound when e counts the pairs of odd rows having a common qubit in A; H3 is what makes the table intersect compute this e.
- C23-R7: in Lean c q / h q with h q = 0 is 0; the hypothesis is only used for q ∈ rows r, r ∈ O, where h q ≥ 1. No change of the statement was needed.

**Programs that use it:** `memory/entries/0028_code23/tools/`, `memory/entries/0029_code24/tools/`

### P12 — Local floors in a slice

**Statement.** Inside one cell of a product code, where each column is a monomial (one vertex) or a binomial (an edge), a set of columns whose syndrome is a given set t of n vertices has at least n - ν columns, ν the matching number of the binomial edges inside t, and at least ceil((n + i)/2), i the number of vertices of t with no neighbour in t. A nonempty zero-syndrome set has at least two columns; if the cell has no monomial, an odd target is impossible. Tables of such minima, computed exactly for all patterns of up to three edges or hashed by a rotation-invariant signature, give further floors.

**Test on the file / hypotheses.**
- every column of the cell has weight 1 or 2 on the cell's checks: test on the file
- the adjacency relation of the cell graph is symmetric

**Use.** The lemma says what a table entry must be; the tables themselves are computed by the program and must be exact minima (or lower bounds) for the floor to be sound.

**Proved in Lean.** `isolated_odd_bound` (Code08.lean); `matching_bound` (Code08.lean); `two_le_card_of_syn_eq_zero` (Code08.lean); `even_wt_syn_of_even` (Code08.lean); `table_le_size_of_orbit` (Code08.lean); `pairing_floor` (Code11.lean)

**What the proving found** (paraphrased).
- C8-R15: exactness cover(t) = |t| − ν needs the adjacency relation to be symmetric, which the catalogue does not state (it holds). The sentinel best=40, the cutoff n<=16 and the memo are not modelled.
- C11-R18, C12-R11 / N12: the catalogue's proof was replaced by removing one column at a time (tjoin_pairing); that the programs' minima are at most the cost of every pairing is the hypothesis hlb of pairing_floor and is not formalized; adjacency must be symmetric, which the catalogue does not state.
- C8-R16: the correlation invariance holds for every reflection constant r; 'tables shared between slices are equal entry by entry' was replaced by pair_filter_floor_shared.

**Not covered by a theorem.** The precomputed tables are not formalized: the three-edge dictionary (C8-R11), the two-cell catalog (C11-R14), the zero-target floors, triple/quad tables and homogeneous floors (COMPUTED BY PROGRAM), the table builds and hashing, 64-bit / PCLMUL arithmetic. Lean proves what a table entry must be for the rule to be valid.

**Programs that use it:** `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`

### P13 — Return distance

**Statement.** In a slice whose qubits form a graph, a path of length l that must close into a cycle of length at most L through a given vertex needs graph distance at most L - l to it; edges already odd can be counted as free.

**Test on the file / hypotheses.**
- the table used is zero at the target and changes by at most one along every edge (it need not be the true distance)

**Use.** Precompute the distance table by breadth-first search once per slice type.

**Proved in Lean.** `le_add_walk_length` (Code01.lean); `hops_le_walk_length` (Code01.lean); `cost_le_walkCost` (Code01.lean); `cost_le_fresh_count` (Code01.lean)

**What the proving found** (paraphrased).
- R24 (b): one of the four properties is not needed (cost(target) = 0 is never used), and dist need not be the true distance; only 'zero on the diagonal, changes by at most one along an edge in its second argument' is used.

**Not covered by a theorem.** That the BFS (fast.cpp:55–64) produces such a table, and that the loop calc (fast.cpp:178–205) ends with a table having the assumed properties, are not formalized (calc is not checked at runtime either). The verified checker check01 tests the distance table by its defining property and the cost table by costOK.

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`

## Reformulations: enumerating special objects

### P14 — Cycle decomposition in slices

**Statement.** If one class of checks partitions the qubits into slices, and inside each slice every qubit lies in exactly two checks of the other classes, the restriction of an undetectable support to a slice is an even subgraph, hence a disjoint union of simple cycles. A support occupying exactly two slices uses the same positions in both; one occupying at least three contains a cycle of length at most W/3; no slice holds more than half of it.

**Test on the file / hypotheses.**
- the class partitions the qubits and, inside each slice, every qubit lies in exactly two of the remaining checks (simple bipartite slice graphs): test on the file

**Use.** Replace the search over qubit sets by a search over cycles in the small slice graph, with exact distance tables. The rule about isolated endpoints is false without a side condition (counterexample: a single 4-cycle); see 'What the proving found' below before reusing that part.

**Proved in Lean.** `veblen` (Code01.lean); `IsCircuit.exists_path` (Code01.lean); `mem_iff_of_two_slices` (Code01.lean); `shortest_le_third` (Code01.lean); `two_mul_card_slice_le` (Code01.lean); `card_oddPos_add_card_isolated_le_of_residual` (Code01.lean)

**What the proving found** (paraphrased).
- code1 isolated-endpoint rule: false as written without a side condition (counterexample: one 4-cycle); the condition holds wherever the program uses it.
- R19 needs condition (P) for S, which the statement does not list: take S a single 4-cycle in one slice and T = S; the bound reads 4 + (isolated) ≤ 0. The minimal hypotheses are in card_oddPos_add_card_isolated_le_of_residual.
- R14 (a): Lean defines a circuit as a minimal nonempty even edge set; the converse (every simple closed path is a circuit) is not proved and not needed.
- R21 holds more generally: it needs only pairwise distinct positions (Set.InjOn Prod.snd C).

**Not covered by a theorem.** C1-R15 (the DFS Path::rec enumerates every simple cycle through the start edge) is a claim about a loop and is not formalized; the bit masks of R19 are code. The three-or-more-slice search as one theorem is not formalized for the solver (it is inside check01_sound for the verified checker).

**Programs that use it:** `memory/entries/0002_code1/tools/`, `memory/entries/0003_code2/tools/`

### P15 — Pairing graph and Moore bound

**Statement.** In a code where every qubit lies in at least c >= 3 X-checks and no two X-checks share two qubits, pairing the qubits of a logical v inside each check makes a simple graph of minimum degree c on wt(v) vertices. A graph of girth g and minimum degree c has at least the Moore number M_c(g) of vertices (odd g = 2r + 1: 1 + c·Σ_{i<r}(c-1)^i; even g = 2r: 2·Σ_{i<r}(c-1)^i). So v contains a chordless polygon of the Tanner graph with at most g_max qubits, the largest g with M_c(g) <= wt(v).

**Test on the file / hypotheses.**
- every qubit lies in at least c >= 3 checks of hx: test on the file
- no two checks of hx share two qubits (no 4-cycles in the Tanner graph): test on the file

**Use.** Root the search at short polygons: enumerate all chordless polygons with at most g_max(W) qubits up to symmetry, and grow each. This is the reformulation behind the fastest searches in the library.

**Proved in Lean.** `moore_odd` (Moore.lean); `moore_even` (Moore.lean); `pairGraph_degree` (Code06.lean); `exists_tanner_cycle_of_pairGraph_cycle` (Code06.lean); `hasPolygon_of_card_lt_mooreCubic` (Code06.lean); `chordless_of_shortest` (Code06.lean)

**What the proving found** (paraphrased).
- C6-R8–R10 (T4, T5): only 'every qubit of L lies on at least d + 1 rows' is used (not exactly 3), which gives the degree-4 statement for code7 at no cost. H3 is needed for the degree count (R8) but not for R10.
- C6-R9: soundness does not use that M is increasing; the cases gmax < 3 (four_le_card_of_closed) and a loop that ends without break (hasPolygon_card) are covered; the catalogue does not discuss them.

**Not covered by a theorem.** Floating-point pow in the gmax computation (code7 P:129) is an implementation detail.

**Programs that use it:** `memory/entries/0008_code6/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P16 — Shortest root

**Statement.** Rooting the search at a shortest chordless polygon of the target, no extension may create a polygon shorter than the root, and every check meets the target in a number of qubits bounded by the root length. If a check meets the target four or more times, the support is large: for root lengths 6, 7, 8 its weight is at least 28, 39, 60.

**Test on the file / hypotheses.**
- the root is a shortest chordless polygon of the target (through the symmetry normal form)
- thresholds 28 and 60: every qubit in at least 3 checks; threshold 39: every qubit in exactly 3 checks

**Use.** Ban a qubit when selecting it would close a polygon shorter than the root. Use the thresholds to cap the number of target qubits per check.

**Proved in Lean.** `hasPolygon_of_new_qubit` (Code06.lean); `not_mem_of_makesShortCycle` (Code06.lean); `card_ge_28_of_four_hits` (Code06.lean); `card_ge_39_of_four_hits` (Code06.lean); `card_ge_60_of_four_hits` (Code06.lean); `row_capacity` (Code24.lean)

**What the proving found** (paraphrased).
- code10 third-hit rule: the threshold 39 needs column degree exactly 3; the thresholds 28 and 60 need only degree at least 3. Both codes have degree exactly 3.
- C10-R17 (T11): H3 is not a hypothesis; the bound 39 needs 'exactly 3' (the step ⌈32/3⌉ uses the upper bound); the proof required local-degree variants of two shared Moore lemmas.
- C6-R15 (T9): the Lean lemma takes any walk of e edges in the qubit graph and needs no H3; 'e ≥ 1' is not formalized (not used by the rule).
- C24-R18: H3 is not a hypothesis; the corollary 'at most 2⌊W / (2(2^⌊g/2⌋ − 1))⌋' needs g ≥ 2 (for g ≤ 1 the divisor is 0); the program has g ≥ 4.

**Not covered by a theorem.** That members, adj, zone (cycles.cpp) and the corresponding code in fast.cpp find a walk of the qubit graph on the selected set is an implementation detail.

**Programs that use it:** `memory/entries/0008_code6/tools/`, `verification/rules/programs/code7/`, `memory/entries/0014_code10/tools/`, `memory/entries/0018_code14/tools/`, `memory/entries/0019_code15/tools/`, `memory/entries/0020_code16/tools/`, `memory/entries/0021_code17/tools/`, `memory/entries/0022_code18/tools/`, `memory/entries/0023_code19/tools/`, `memory/entries/0024_code20/tools/`, `memory/entries/0026_code22/tools/`, `memory/entries/0029_code24/tools/`, `memory/entries/0031_code26/tools/`, `memory/entries/0032_code27/tools/`, `memory/entries/0033_code28/tools/`

### P17 — Small cubic graphs

**Statement.** Every nonempty graph of minimum degree at least 3 on at most 22 vertices has a cycle of length at most 6.

**Test on the file / hypotheses.**
- the pairing graph of the target has minimum degree at least 3 (column degree and no 4-cycles, as for the Moore bound)

**Use.** Sharpens the Moore bound at one size: a logical of weight <= 22 contains a polygon with at most 6 qubits.

**Proved in Lean.** `exists_cycle_le_six_of_card_le_22` (Code24.lean); `not_cubic_girth7_card22` (Code24.lean); `moore_identity_nat` (Code24.lean); `hasPolygon_six_of_card_le_22` (Code24.lean)

**What the proving found** (paraphrased).
- C24-R9: as written ('at most 22 vertices … contains a cycle of length at most 6') the statement is false for the graph with no vertices; the Lean theorem assumes Nonempty V, and uses minimum degree ≥ 3 instead of degree = 3.
- C24-R9 proof: the reviewer's second proof was formalized, not the agent's (no eigenvalues, no irreducibility); the identity is proved entrywise over ℕ and traces computed in ZMod 7.

**Not covered by a theorem.** The sharpness remark (smallest cubic graph of girth 7 has 24 vertices) is not proved in Lean.

**Programs that use it:** `memory/entries/0029_code24/tools/`

### P18 — Projection onto a classical factor

**Statement.** In a hypergraph product, every nontrivial logical operator restricted to a block projects onto a nonzero codeword of a classical factor or of its transpose. Hence d is the least of the classical distances of the factors and their transposes that have nonzero kernel.

**Test on the file / hypotheses.**
- the rows of the file are exactly the check rows of the product model, row by row: test on the file
- the minimum weights of the classical factors are computed exactly (complete enumeration)

**Use.** Recognise the product, extract the factors, compute their distances; no search over the quantum code is needed.

**Proved in Lean.** `exists_stabilizer_of_projections_vanish` (Product.lean); `min_le_weight_of_logical` (Product.lean); `min_le_wt_of_logical` (Code03.lean); `min_le_wt` (Code03.lean); `mulVec_proj_mem_ker` (Code03.lean); `factor63_min_weight` (Cert03.lean)

**What the proving found** (paraphrased).
- C3-R6 / shared lemma: the shared Product.min_le_weight_of_logical asks for the bound on ker A even when ker B = 0 (and symmetrically); the program needs it only when the other kernel is nonzero. Code03.min_le_wt_of_logical proves the guarded form.
- The factor minimum weights were COMPUTED BY PROGRAM (hypotheses hmin, hatt); the computed facts are now PROVED independently in Cert03.lean.

**Not covered by a theorem.** The Python routines circulant, kernel, lightest (Gray code) and reverse are not formalized; their outputs enter as computed facts, now proved in Cert03.lean.

**Programs that use it:** `memory/entries/0004_code3/tools/`, `memory/entries/0006_code5/tools/`

### P19 — Parities on disjoint fibres

**Statement.** In the 4D toric code, every nontrivial logical class has odd parity on all L² disjoint fibres of some orientation, so it meets each of them and has weight at least L².

**Test on the file / hypotheses.**
- the file is the 4D torus model, row by row: test on the file
- the ranks of the two check matrices are the computed ones

**Use.** A proof by detection functionals; no search.

**Proved in Lean.** `card_le_wt_of_fibres` (Detect.lean); `mem_S_of_functionals_vanish` (Detect.lean); `parity_slice_const` (Code04.lean); `card_sq_le_wt_of_odd_slice` (Code04.lean); `toric_lower_bound` (Code04.lean)

**What the proving found** (paraphrased).
- code4: the small-weight rule for controls does depend on the computed ranks, contrary to the catalogue.
- C4-R13 depends on the computed ranks; the rule file says it does not. In Lean, six_le_wt_of_cycle needs hdim (ranks) and hgen (cyclic period); without them only five_le_wt_of_cycle is proved.
- C4-R7 needs a cyclic period: the explicit hypothesis hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s, discharged for ZMod 6 in code4_distance. Lean proves orthogonality (same parity on D and D′), not span membership of D + D′.

**Not covered by a theorem.** The ranks 3885 were computed by torus.py (hypotheses hrE, hrC); they are now proved in Cert04.lean. The Python echelon/reduce_by routines are not formalized.

**Programs that use it:** `memory/entries/0005_code4/tools/`

### P20 — Slices with a shared budget

**Statement.** If slices partition the qubits, the weight is the sum of the weights in the slices; floors per slice add up, and the slices can be merged in order of increasing cost, stopping when the budget W is exceeded (event merge). In a layered code a word is undetectable iff each of its two projections is, and the cheaper projection bounds its weight.

**Test on the file / hypotheses.**
- the slices partition the qubits
- layered form: the rows of layer h lie in P_h ∪ Y; the cost statement also needs P_0 ∩ P_1 = ∅

**Use.** The statement the search needs is about the least event of a completion, not some event; the written argument in the earlier program's proof file omits that step.

**Proved in Lean.** `wt_eq_sum_sliceWt` (Code08.lean); `budget_stop` (Code08.lean); `event_merge` (Code08.lean); `least_event_mem_initial` (Code08.lean); `event_merge_step` (Code11.lean); `min_cost_le` (Code25.lean)

**What the proving found** (paraphrased).
- code8 event merge: the agent's own proof.md omits a step; the reviewer supplied it and Lean confirms that step is what the proof needs.
- C8-R18: the step the reviewer supplied (the least event of a completion, not merely some event, lies among the first R − Σl + 1) is least_event_mem_initial; part (a) holds for every initial segment with at least R − Σl + 1 events.
- C11-R12 / N11: proved for any step g > 0; the statement the search needs is about the least event of a completion; the catalogue's counting argument only gives some event.
- C23-R2 (a) holds without P₀ ∩ P₁ = ∅: it needs only that the rows of layer h lie in P_h ∪ Y. Disjointness (H7) is needed for the cost statement, C23-R2 (b).

**Not covered by a theorem.** search_reaches_target proves the induction along the search for a model; deriving its hypotheses (hroot, hgate, hfloor) for the concrete slices of code8/9 is not done. The joining loop of code23 (C23-R11) is not a lemma.

**Programs that use it:** `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0028_code23/tools/`

### P21 — Pure slices

**Statement.** A logical supported on a single slice lies in the kernel of the slice's small check matrix; that kernel is computed exactly and all its words of weight at most W are enumerated. Every logical is either pure (on one slice) or mixed, and the two cases are searched separately.

**Test on the file / hypotheses.**
- the slice check matrix is the restriction of the file's checks to the slice

**Use.** Handles the cheap case exhaustively and lets the mixed search assume at least two occupied slices.

**Proved in Lean.** `exists_logical_block` (Code08.lean); `Sector.exists_logical_piece` (Decompose.lean); `pure_or_mixed` (Code08.lean); `pure_excluded_of_cover` (Code11.lean); `exists_logical_in_P0` (Code25.lean)

**What the proving found** (paraphrased).
- C23-R3: the bijection P₁ → P₀ is taken as a permutation σ of all qubits with σ(P₁) ⊆ P₀ that maps zero-syndrome words inside P₁ to zero-syndrome words; H3 (identical private incidence in local numbering) is what makes such a σ exist, and that step is an input fact.

**Not covered by a theorem.** That Linear::build (and the Python kernel routines) return a kernel basis, and the enumeration of the whole kernel, are not formalized (C8-R6 (b), C11-R7 (b) COMPUTED BY PROGRAM). The code8v2 checker uses kernel certificates instead.

**Programs that use it:** `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0028_code23/tools/`

## Covers and linear algebra

### P22 — Affine kernels with frozen coordinates

**Statement.** Once part of a word and its required syndrome on a set K of checks are fixed, the completions inside a set of qubits form an affine space a_0 + span(B), computed by elimination and enumerated by a Gray code. If the coordinates on which all of B vanish already carry too much weight, the whole coset is discarded.

**Test on the file / hypotheses.**
- a_0 and B are an exact solution and kernel basis of the restricted system

**Use.** Turns the innermost levels of a search into linear algebra. Check the elimination output (syndrome of a_0, kernel membership of B) rather than trusting the loop.

**Proved in Lean.** `affine_solutions` (Code08.lean); `mem_span_range_iff_subset_sum` (Code08.lean); `frozen_weight_le` (Code21.lean); `coset_fixed_coords` (Code11.lean); `bisection_prune` (Code11.lean); `exact_matching` (Code21.lean)

**What the proving found** (paraphrased).
- C21-R10, R11: the elimination is represented by its output: linear maps ρ, repr with syn(repr y) = y + ρ y and ρ ∘ syn = 0. Parts (a), (b) of R10 (kernel basis, echelon basis) are statements about the loop and are not formalized.
- C25-R5 (a): the statement proved is about spans; linear independence of the new list (that it is a basis) is not proved and not used.

**Not covered by a theorem.** Gaussian elimination and Gray-code loops of the solvers (Linear::build/solve, fused.cpp, Gray walks, code25 window kernels) are not formalized; the code29/30 checker proves its own elimination and coset search (e.g. frozen_le, cosetQ_sound in Check29Chunk.lean).

**Programs that use it:** `memory/entries/0010_code8/tools/`, `memory/entries/0011_code9/tools/`, `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0030_code25/tools/`, `memory/entries/0034_code29/tools/`, `memory/entries/0035_code30/tools/`

### P23 — Occupancy

**Statement.** If every qubit lies in at most two rows of a family R and a word v meets every row of R evenly, every row it occupies holds at least two of its qubits, so it occupies at most wt(v) - m/2 rows, m the number of its qubits that lie in only one row of R; if R partitions the qubits, at most wt(v)/2. In a patch structure where an occupied patch holds at least three qubits, at most floor(W/3) patches are occupied.

**Test on the file / hypotheses.**
- every qubit lies in at most two rows of the family: test on the file
- patch form: the rows of a patch contain only qubits of that patch

**Use.** Gives the number k of rows or patches a light word can touch, which is what a covering family needs.

**Proved in Lean.** `occupied_rows_bound` (Code11.lean); `occ_card_le_half` (Code11.lean); `occ_card_le_wt` (Code11.lean); `two_mul_occupied_le` (Code25.lean); `three_mul_occ_le` (Check29Geom.lean)

**What the proving found** (paraphrased).
- C12-R20 / N2, N3: N3 as listed in the catalogue omits the column-weight hypothesis (≤ 2 in the check row) that N1 needs; selector_cover_ker has it.
- C11-R8: K == W/2 is runtime-checked at 11K:96.

**Programs that use it:** `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0030_code25/tools/`, `memory/entries/0034_code29/tools/`, `memory/entries/0035_code30/tools/`

### P24 — Covering families

**Statement.** If a family of p-subsets of {1..N} contains every k-subset in some member, any word that occupies at most k patches lies inside the qubits of one member, and searching each member's kernel finds it. Variants: covering designs, residue-class product covers, disjoint information sets, windows of fixed rows.

**Test on the file / hypotheses.**
- the family is a cover: verify it by an exact test in the run, not by construction alone
- the occupancy bound that gives k

**Use.** Combine with occupancy and affine kernels: a few thousand small kernels replace a search over supports.

**Proved in Lean.** `product_cover` (Code11.lean); `selector_cover_ker` (Code11.lean); `group_cover` (Code11.lean); `card_le_wt_of_infosets` (Code11.lean); `cover_of_verifier` (Code21.lean); `exists_translate_le_avg` (Code25.lean); `covDFS_sound` (Check29Geom.lean)

**What the proving found** (paraphrased).
- C11-R9 / N6: proved as stated, with three hypotheses that the catalogue leaves implicit: K ≤ |Z₄₅|, the map time ↦ (class, position) is injective, and the three structural facts about translation by 1 and by g.
- C12-R24 (c) / N19 needs s < b (some set is left); stated for an arbitrary subset tested of the sets, not only an initial segment.
- (H9): the selector bank of code12 has dimension D = 31 — checked by no program; cyclic_summands_independent proves the general statement behind the reviewer's hand computation.
- C21-R9: that the six tables of the ledger pass the test was checked at runtime once (the .checked files carry no digest), and that verify_fast.cpp:27-37 performs the test is a statement about code.
- C25-R8 holds for every finite abelian group and every window; the primality argument of the review (127 is prime, so a shift-closed set of 127 rows is one orbit) is not formalized.

**Not covered by a theorem.** The concrete covers are data: the designs of cover44 (computed, audited outside certify.sh), covers[n][t], bank31.dat, the Reed–Solomon basis, the six cover tables of code21 (t = 11–15). The code29/30 checker verifies its own cover (job 0).

**Programs that use it:** `memory/entries/0015_code11/tools/`, `memory/entries/0016_code12/tools/`, `memory/entries/0017_code13/tools/`, `memory/entries/0025_code21/tools/`, `memory/entries/0030_code25/tools/`, `memory/entries/0034_code29/tools/`, `memory/entries/0035_code30/tools/`

### P25 — Cycle lemma

**Statement.** For integers x_0..x_{m-1} >= 0 with sum k there is a rotation r such that x_{r+1} + ... + x_{r+j} <= k·j/m for all j. With a cyclic symmetry that steps through the rows, a target can be translated so that its occupation of the rows in order never runs ahead of its average (quota rotation).

**Test on the file / hypotheses.**
- a cyclic symmetry τ that maps row t to row t + 1 in the order used: test on the file
- the step of the row order is a unit modulo the period; k < m for the tie rule

**Use.** Prunes prefixes that are too full. The normal form must be reachable for every logical, so define the quota from the weight of the target, then relax it to the cutoff.

**Proved in Lean.** `IsQuotaOrigin.cycle_lemma` (Code07.lean); `exists_isQuotaOrigin` (Code07.lean); `exists_translate_anchored` (Code07.lean); `cycle_lemma` (Code25.lean); `prefix_caps_of_rotation` (Code25.lean)

**What the proving found** (paraphrased).
- R15, ties: IsQuotaOrigin.next_eq_zero has the hypothesis k < m (code7: k ≤ 16 < 127); the remark 'the other reading would make the origin empty' is true only when k < m.
- R15, application: S5 is not needed for the rotation; the unit hypothesis is needed and is used once. The normal form must be reachable for every logical, so it cannot mention the cutoff: Anchored uses k = |L'|/2, and Anchored.quota relaxes to K = W/2 afterwards.
- R17: the stated proof applies the quota at position J_ℓ; this needs J_ℓ ≤ m − 1 and separately the case J_ℓ = 0 (empty sum); both are implicit in the review.
- C25-R4: not formalized: the relabelling 'the occupancy sequence of σ^{-12r}(v) is the rotation by r of that of v', which needs a model of the row order c_j = σ^{12j}(c).

**Not covered by a theorem.** Maintenance of slack/cut/bans under add and undo (code7 Q:128–145) and the code25 row-order relabelling are not formalized; step 56 being a unit is not asserted by the program.

**Programs that use it:** `verification/rules/programs/code7/`, `memory/entries/0030_code25/tools/`

### P26 — Linear labels

**Statement.** Assign to each check a vector λ_r such that the sum of λ_r over the checks through q vanishes for every qubit q already decided. Then every completion X satisfies Σ_{q in X} σ(q) = T for a computable target T. If T ≠ 0 and no one or two available qubits sum to T, no completion with at most two further qubits exists.

**Test on the file / hypotheses.**
- the remaining budget outside is at most 2. The test is unsound for 3 (a counterexample is proved)

**Use.** A constant-time leaf test near the cutoff. Enforce the budget condition in the source, not by a compile flag.

**Proved in Lean.** `labelTest_sound` (Code07.lean); `labels_annihilate` (Code07.lean); `label_identity` (Code07.lean); `fewExtra_sound` (Code07.lean); `fewExtra_unsound_three` (Code07.lean)

**What the proving found** (paraphrased).
- code7 label test: valid only for an outside budget of at most 2. A build with -DHGAP=3 would be unsound; a counterexample is in Code07. The builds used had HGAP=2.
- C7-R14: 'HGAP ≤ 2' is NOT A LEMMA — a compile-time flag (-DHGAP=2), guard at Q:307, not enforced in the source.
- R14: labels may live in any commutative monoid with x + x = 0; part (iii) needs neither column degree 4 nor distinct pivot rows. The failure at budget 3 is shown at the level of signatures; it is not an instance inside code7.

**Not covered by a theorem.** The hash table / bloom filter of the pair lookup is an implementation detail. In the verified checker check07 the label test is a certificate the checker verifies.

**Programs that use it:** `verification/rules/programs/code7/`

### P27 — Evaluation-code lemma

**Statement.** For at most 15 points of F_2^11 there are two affine functions with independent gradients that vanish on all but at most three of them, the exceptions taking one value, two equal values, or three distinct values. This lets a search cover all words of small weight by affine planes modulo the shift.

**Test on the file / hypotheses.**
- the row labels are pairwise different
- the primary rows partition the qubits

**Use.** Specific to codes whose rows are labelled by a small field; the cover by stored planes must be verified at run time.

**Proved in Lean.** `evaluation_code_lemma` (Code21.lean); `sphere_packing` (Code21.lean); `flat_cover_complete` (Code21.lean); `exists_enumeration` (Code21.lean); `pattern_shift` (Code21.lean)

**What the proving found** (paraphrased).
- C21-R7: the proof is different: no parity-check matrix, no dual code, no Hamming or simplex code; two counting arguments. The fact 𝟙 ∈ C is not used.
- flat_cover_complete assumes that the row labels are pairwise different (C21-R5 (a)) and that the primary rows partition the qubits; it does not mention the translate to a stored plane or the block.
- C21-R8: that the 7,843 stored planes meet every orbit is checked at runtime (flats.py, flat_geometry.py, cover_audit.py); 'a change of basis of the plane permutes the non-zero values' is NOT FORMALIZED.

**Not covered by a theorem.** T21-2 first half (every plane is a translate of a stored one: a computation over 698,027 planes on data not in Lean) is not formalized; the translate to a stored plane (C21-R8) and the block (C21-R9) are not composed with flat_cover_complete.

**Programs that use it:** `memory/entries/0025_code21/tools/`

### P28 — Local improvement

**Statement.** If adding one or two stabilizer generators to part of a candidate gives a set of the same or lower cost in the normal form, the candidate is not the target; an equal-cost replacement (mirror) constrains every extension in the same way as the original. Priced trees around each spoke of the root polygon give a further additive bound.

**Test on the file / hypotheses.**
- hx·hzᵀ = 0
- priced trees: the value used for a spoke is at most the price of every tree below it, and the prices in each row sum to at most the unit

**Use.** Extends the majority rule from one generator to pairs. Costly to implement; worth it only when the plain polygon search stalls.

**Proved in Lean.** `partial_improvement` (Code22.lean); `partial_improvement_le` (Code22.lean); `prio_le_of_cyclic_replacement` (Code22.lean); `mirror_legal` (Code22.lean); `priced_spoke_trees` (Code22.lean); `exists_isCostMin4_rooted` (Code22.lean)

**What the proving found** (paraphrased).
- C22-R5: the cost is nested to the left; k(L) is 0 when L has no polygon; (a) then needs neither k < ∞ nor ℕ ∪ {∞}.
- C22-R14, R15: the hypothesis 'P is a polygon of size k(L)' is used only as |P| = k(L); mirror_legal is stated for any selected set inside v + g.
- C22-R18: H3 is not a hypothesis; prices are natural numbers with Σ_i price x i ≤ U; the proof treats R = 1 separately (the written proof's 'R < G' follows from 2(R − 1) < G only for R ≥ 2).

**Not covered by a theorem.** That the AND-OR structure of moore.hpp contains every injective tree and dp is a lower bound (hm), the price updates (hprice), the computation of P + g and its weights, the union-find, and the replay of add/undo in the mirrors are implementation details, not formalized.

**Programs that use it:** `memory/entries/0026_code22/tools/`

