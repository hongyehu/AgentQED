# Lean modules of `QEDVerify`

All files are in `verification/lean/QEDVerify/`. "Theorems" is the number of `theorem` and `lemma`
declarations in the file, comments excluded (definitions, structures and examples are not counted). Every
statement in these files is proved: there is no `sorry`, and `Audit.lean` prints the axioms of the headline
theorems, which are Lean's standard `propext`, `Classical.choice` and `Quot.sound` (the certificates add one
named axiom per use of `native_decide`, i.e. of compiled evaluation).

Totals: 128 files, 2760 theorems and lemmas.

How the modules relate to the rest of this folder: the lemmas P1–P28 of `RULES.md` name their theorems with the
file they are in; `BY_CODE.md` lists, per code, the rule modules and the checker or certificate modules;
`../LEVELS.md` gives, per code, the soundness or certificate theorem that backs the lower bound.

## Shared definitions and rules

| Module | Theorems | Covers |
|---|---|---|
| `Basic` | 13 | One sector of a CSS code (`Sector`: undetectable operators `K = ker hx`, stabilizers `S = rowspace hz ≤ K`), logical operators, weight, exclusion of weights ≤ W |
| `Minimality` | 9 | Rules for a minimum-weight (or least-cost, with a tie-break) logical: no proper closed subset (P2), stabilizer majority and its tie forms (P3) |
| `Cuts` | 10 | Odd checks need one more qubit, sibling exclusion when branching (P7), disjoint odd cuts (P10), even weight from an all-ones check and the step from W to W + 1 (P4) |
| `Symmetry` | 11 | Symmetries preserve logicals and cost, normal forms by symmetry and their composition with the minimality rules (P5), sector exchange (P6) |
| `Decompose` | 3 | A logical made of disjoint zero-syndrome pieces contains a logical piece of no greater weight (P21) |
| `Detect` | 5 | Parity functionals on disjoint fibres and detection of every logical by functionals (P19; 4D toric code) |
| `Product` | 10 | Hypergraph-product distance bound by projection onto the classical factors (P18) |
| `Moore` | 28 | Moore bound for graphs of minimum degree d + 1, odd and even girth; cubic and degree-4 forms (P15) |
| `Audit` | 0 | Prints `#print axioms` for the headline theorems |

## Rules of each program family

| Module | Theorems | Codes | Covers |
|---|---|---|---|
| `Code01` | 135 | code1, code2 | Slices and cycles of the lifted grid: cycle decomposition in slices, two-slice and multi-slice cases, return-distance and counting bounds (P13, P14) |
| `Code03` | 139 | code3, code5 | Square hypergraph products of one circulant in the program's numbering, the sector relabelling, and the generic fallback search (P18, P6) |
| `Code04` | 130 | code4 | The 4D toric code for a general period: cell model, cycles and boundaries, parity on fibres (P19) |
| `Code06` | 128 | code6, code10; reused for code7, code14–code28 | Pairing graph and Moore bound, short and chordless polygons, shortest root and third-hit thresholds, cut cleaning, row-space test, normal form with rooted polygons (P5, P8–P10, P15, P16); stated for any column degree |
| `Code07` | 112 | code7 | Quota rotation (cycle lemma), linear labels and the counterexample at budget 3, peeling, class bounds (P25, P26, P9, P10) |
| `Code08` | 132 | code8, code9; reused for code11–code13 | Slices with a shared budget: cell decomposition, local floors and tables, event merge, pure slices, affine kernels (P12, P20–P22) |
| `Code11` | 141 | code11, code12, code13 | Covers of pure words, occupancy, selector and group covers, shortened kernels and peeling, pairing floor, even weight from odd column degrees (P23, P24, P4, P12) |
| `Code21` | 60 | code21 | Evaluation-code lemma over GF(2¹¹), completeness of the flat cover, frozen coordinates and exact matching (P27, P22, P24) |
| `Code22` | 28 | code22 | Four-level normal form, local improvement by one or two generators, mirrors, priced spoke trees (P28) |
| `Code24` | 55 | code24 | No cubic graph on 22 vertices has girth 7, small polygons, clash bound, row capacity (P17, P11, P16) |
| `Code25` | 22 | code23, code25 | code25: occupancy, cycle lemma with prefix caps, windows of fixed rows, span shortening; code23: layer separation, projected cost, price bound, pure words, minimal pieces (P11, P20–P25) |
| `Code01_Open`, `Code03_Open`, `Code04_Open`, `Code06_Open`, `Code08_Open`, `Code11_Open`, `Code24_Open` | 0 each | — | Notes on the scope of the proofs and the implementation details outside Lean |
| `Code07_Open` | 12 | code7 | Completeness of the polygon seed list up to translation (`seeds_complete` and variants), proved as stated |

## Certificates (theorems about the input files)

| Module | Theorems | Codes | Covers |
|---|---|---|---|
| `Cert03` | 69 | code3, code5 | `code3_dZ_ge`, `code3_dX_ge`, `code3_attained`, `code3_witness`; the same for code5. The file is the product model (row by row, by `native_decide`); the factor codes' minimum weights by enumeration in the kernel |
| `Cert04` | 41 | code4 | `code4_dZ_ge`, `code4_dX_ge`, `code4_attained`, `code4_k`, `code4_distance`. The file is the 4D torus model; the ranks (3885) from a triangular family of rows; the witness |

The embedded input files are in [`verification/lean/data/`](../lean/data/).

## Verified checkers

A checker is a search written in Lean. Its `…Def` file contains everything the executable runs (Lean core and
`Std` only, no Mathlib), its `…Main` file the command-line driver, and its `…Sound` file the theorem that if the
input test and every job return `true`, the sector has no logical operator of weight ≤ W. The other files are
parts of the soundness proof.

| Checker | Codes | Soundness theorem | Files (theorems) | Total |
|---|---|---|---|---|
| `check01`: slices and cycles | code1, code2 | `check01_sound`, `check01_even` | `Check01Def` (0), `Check01Main` (0), `Check01SoundBase` (18), `Check01SoundA` (15), `Check01SoundB1` (15), `Check01SoundB` (12), `Check01SoundIn` (27), `Check01Sound` (24) | 111 |
| `check06`: short polygon, one cyclic translation (generation 1) | code6, code10, code14–code16, code22 | `check06_sound`, `check06_sound_parts`, `check06_even`, `check06_distance` | `Check06Def` (0), `Check06Main` (0), `Check06Base` (12), `Check06Input` (11), `Check06Shift` (22), `Check06Enum` (41), `Check06Grow` (75), `Check06Sound` (8) | 169 |
| `check06v2`: short polygon, torus translations (generation 2) | code17–code20, code26–code28 | `check06v2_sound`, `check06v2_sound_parts`, `check06v2_even`, `check06v2_distance` | `Check06v2Def` (0), `Check06v2Main` (0), `Check06v2Torus` (28), `Check06v2Canon` (7), `Check06v2Sound` (10); builds on `Check06Grow`, `Check06Sound` | 45 |
| sector-exchange test for the polygon checkers | code14–code20, code26–code28 (tested, not needed: both sectors were run) | `exchange_sound`, `check06_distance_exchange`, `check06v2_distance_exchange` | `Check06v2ExchDef` (0), `Check06v2ExchMain` (0), `Check06v2Exch` (6) | 6 |
| `check07`: short polygon for column degree ≥ 3, with the label test as a verified certificate and a tested sector exchange | code7 | `check07_sound_parts`, `check07_even`, `check07_distance`, `check07_distance_exchange` | `Check07Def` (0), `Check07Main` (0), `Check07Base` (12), `Check07Input` (17), `Check07Shift` (22), `Check07Enum` (41), `Check07Grow` (88), `Check07Sound` (13) | 193 |
| `check07g`: `check07` with the input test "covering class or odd column degree" (copies of the `Check07` files in namespace `QEDVerify.Check07.G`) | code25 | `check07g_sound_parts`, `check07g_even`, `check07g_distance` | `Check07GDef` (0), `Check07GMain` (0), `Check07GBase` (12), `Check07GInput` (18), `Check07GShift` (22), `Check07GEnum` (41), `Check07GGrow` (88), `Check07GSound` (13) | 194 |
| `check08`: slices with a shared budget (generation 1) | code9; code8 at W = 20 | `check08_sound`, `check08_excluded` | `Check08Def` (0), `Check08Main` (0), `Check08Spec` (1), `Check08Listing` (34), `Check08Search` (55), `Check08Bridge` (48), `Check08Wlog` (27), `Check08Sound` (8) | 173 |
| `check08v2`: generation 2, adds stabilizer majority, the isolated-odd bound, the affine shortcut with kernel certificates and the three-edge dictionary | code8 | `check08v2_sound`, `check08v2_excluded` | `Check08v2Def` (0), `Check08v2Main` (0), `Check08v2Bounds` (10), `Check08v2Kernel` (36), `Check08v2Listing` (16), `Check08v2Search` (33), `Check08v2Sound` (11) | 106 |
| `check11`: cover of pure words and the generation-2 slice search for mixed words; sector exchange | code11, code12, code13 | `check11_sound`, `check11_excluded`, `check11_exchange` | `Check11Def` (0), `Check11Main` (0), `Check11Cover` (53), `Check11Rot` (29), `Check11Exch` (4), `Check11Sound` (22) | 108 |
| `check21`: affine-flat cover over GF(2¹¹), valid for W ≤ 28 | code21 | `check21_sound`, `check21_excluded` | `Check21Def` (0), `Check21Main` (0), `Check21Shift` (9), `Check21Pairs` (3), `Check21Chars` (16), `Check21Flat` (1), `Check21Cover` (6), `Check21Events` (15), `Check21Join` (9), `Check21Core` (15), `Check21Block` (16), `Check21BlockCore` (5), `Check21BlockSound` (11), `Check21Sound` (11) | 117 |
| `check23`: generic DPLL search (unit propagation; weight, odd-row-count and packing bounds; certified stabilizer leaves; root = smallest qubit) | code23 | `check23_sound`, `check23_excluded` | `Check23Def` (0), `Check23Main` (0), `Check23Base` (15), `Check23Inv` (14), `Check23Prop` (1), `Check23Bound` (12), `Check23Search` (3), `Check23Job` (5), `Check23Vec` (12), `Check23Leaf` (16), `Check23Sound` (2) | 80 |
| `check24`: the trusted part of `check06` unchanged, with a larger untrusted oracle; run on a relabelled file, with the bound carried back to the original | code24 | `check24_sound`, `check24_distance`, `check24_relabel`, `check24_relabel_distance` | `Check24Def` (0), `Check24Main` (0), `Check24Sound` (5), `Check24RDef` (0), `Check24RMain` (0), `Check24R` (6); builds on `Check06Sound` | 11 |
| `check29`: patch cover with a verified elimination and coset search | code29, code30 | `check29_sound`, `check29_excluded` | `Check29Def` (0), `Check29Main` (0), `Check29Span` (36), `Check29Chunk` (58), `Check29Geom` (27), `Check29Sound` (33) | 154 |

The `…Def` and `…Main` files contain only definitions, which is why their count is 0. Theorem names are in the
namespace of the checker, for example `QEDVerify.Check06.check06_sound` or `QEDVerify.Check07.G.check07g_distance`.
