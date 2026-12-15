# Rules and Lean modules per code

For each code: the agent's programs, the number of pruning rules reviewed, the lemmas P1–P28 of `RULES.md` its
rules use (with the rule labels), the Lean modules that prove them, and the verified checker or certificate behind
its lower bound (`../LEVELS.md` gives the cutoffs and theorems). Module names refer to
`verification/lean/QEDVerify/<Module>.lean`; `Check06*` means all files whose name starts with `Check06` (see
`LEAN_MODULES.md`).

Rule labels: `C<n>-R<m>` is rule m of the program of code n, as numbered in the review; `G-R<m>` a rule of the
generic search program shared by code3–code5. The codes code14–code20 and code26–code28 were solved with code6's
program, its symmetry routine adapted to each code; their rules are code6's. The programs of code29 and code30 are
the same files, so code30's rules C30-R2 … C30-R11 are code29's C29-R2 … C29-R11.

The column "Lean modules" is read off `rules.json`: the files of the theorems listed under the code's lemmas (P1
left out, and theorems stated for other codes only left out). General statements sometimes sit in a file named
after another code or a checker, for example a sector-exchange theorem in `Check07Sound`; the module list says
where to look, not which code a file was written for.

## Summary

| Code | [[n, k]] | Reported | Level | Programs | Rules reviewed | Lemmas | Lean modules with the theorems of these lemmas | Checker or certificate |
|---|---|---|---|---|---|---|---|---|
| code1 | [[16384, 4142]] | d = 32 | 1 | `memory/entries/0002_code1/tools/` | 24 (shared with code2) | P1, P2, P3, P4, P5, P7, P8, P9, P13, P14 | Minimality, Cuts, Symmetry, Code01, Code03, Code06, Code08, Code11, Code22 | Check01* (`check01`) |
| code2 | [[32768, 8238]] | d = 32 | 1 | `memory/entries/0003_code2/tools/` | 24 (shared with code1) | P1, P2, P3, P4, P5, P7, P8, P9, P13, P14 | Minimality, Cuts, Symmetry, Code01, Code03, Code06, Code08, Code11, Code22 | Check01* (`check01`) |
| code3 | [[7938, 72]] | d = 32 | 1 | `memory/entries/0004_code3/tools/` | 13, plus G-R1–G-R5 | P1, P2, P4, P5, P6, P7, P9, P18 | Minimality, Cuts, Symmetry, Product, Cert03, Check07Sound, Code03, Code06, Code11 | Cert03 (certificate) |
| code4 | [[7776, 6]] | d = 36 | 1 | `memory/entries/0005_code4/tools/` | 13, plus G-R1–G-R5 | P1, P2, P5, P6, P7, P9, P19 | Minimality, Cuts, Symmetry, Detect, Check07Sound, Code03, Code04, Code06 | Cert04 (certificate) |
| code5 | [[14450, 128]] | d = 40 | 1 | `memory/entries/0006_code5/tools/` | 14, plus G-R1–G-R5 | P1, P2, P4, P5, P6, P7, P9, P18 | Minimality, Cuts, Symmetry, Product, Cert03, Check07Sound, Code03, Code06, Code11 | Cert03 (certificate) |
| code6 | [[1270, 28]] | d = 42 | 1 | `memory/entries/0008_code6/tools/` | 17 | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06* (`check06`) |
| code7 | [[1270, 260]] | 32 ≤ d ≤ 48 | 1 | `rules/programs/code7/`, `memory/entries/0009_code7/tools/` | 20 | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16, P25, P26 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code07, Code08, Code11, Code22 | Check07* (`check07`) |
| code8 | [[875, 35]] | d = 35 | 1 | `memory/entries/0010_code8/tools/` | 19 | P1, P2, P3, P4, P5, P6, P7, P8, P12, P20, P21, P22 | Minimality, Cuts, Symmetry, Decompose, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check08v2* (`check08v2`); also Check08* |
| code9 | [[861, 45]] | d = 26 | 1 | `memory/entries/0011_code9/tools/` | 18 | P1, P2, P3, P4, P5, P6, P7, P8, P12, P20, P21, P22 | Minimality, Cuts, Symmetry, Decompose, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check08* (`check08`) |
| code10 | [[10240, 4108]] | d = 32 | 1 | `memory/entries/0014_code10/tools/` | 18 | P1, P2, P3, P4, P5, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Code03, Code06, Code08, Code11, Code22 | Check06* (`check06`) |
| code11 | [[4770, 784]] | d = 46 | 2 (d ≥ 22 checked) | `memory/entries/0015_code11/tools/` | 23 | P1, P2, P3, P4, P5, P6, P7, P8, P12, P20, P21, P22, P23, P24 | Minimality, Cuts, Symmetry, Decompose, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check11*, Check08v2* (`check11`) |
| code12 | [[5278, 1456]] | 31 ≤ d ≤ 58 | 2 (d ≥ 19 checked) | `memory/entries/0016_code12/tools/` | 27 | P1, P2, P3, P4, P5, P6, P7, P8, P12, P20, P21, P22, P23, P24 | Minimality, Cuts, Symmetry, Decompose, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check11*, Check08v2* (`check11`) |
| code13 | [[4350, 1200]] | d = 25 | 1 | `memory/entries/0017_code13/tools/` | 25 | P1, P2, P3, P4, P5, P6, P7, P8, P12, P20, P21, P22, P23, P24 | Minimality, Cuts, Symmetry, Decompose, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check11*, Check08v2* (`check11`) |
| code14 | [[630, 12]] | d = 34 | 1 | `memory/entries/0018_code14/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06* (`check06`) |
| code15 | [[930, 18]] | d = 36 | 1 | `memory/entries/0019_code15/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06* (`check06`) |
| code16 | [[558, 10]] | d = 32 | 1 | `memory/entries/0020_code16/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06* (`check06`) |
| code17 | [[540, 8]] | d = 32 | 1 | `memory/entries/0021_code17/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code18 | [[1152, 4]] | d = 36 | 1 | `memory/entries/0022_code18/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code19 | [[2592, 8]] | d = 36 | 1 | `memory/entries/0023_code19/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code20 | [[864, 4]] | d = 40 | 1 | `memory/entries/0024_code20/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code21 | [[1068, 362]] | 32 ≤ d ≤ 34 | 2 (d ≥ 26 checked) | `memory/entries/0025_code21/tools/` | 16 | P1, P4, P5, P6, P8, P22, P24, P27 | Cuts, Symmetry, Check07Sound, Code06, Code08, Code11, Code21 | Check21* (`check21`) |
| code22 | [[28800, 62]] | 54 ≤ d ≤ 144 | 2 (d ≥ 38 checked) | `memory/entries/0026_code22/tools/` | 23 | P1, P2, P3, P4, P5, P7, P8, P9, P10, P15, P16, P28 | Minimality, Cuts, Symmetry, Moore, Code03, Code06, Code08, Code11, Code22 | Check06* (`check06`) |
| code23 | [[1200, 240]] | d = 20 | 1 | `memory/entries/0028_code23/tools/` | 12 | P1, P2, P3, P5, P7, P8, P9, P11, P20, P21 | Minimality, Cuts, Symmetry, Decompose, Code03, Code06, Code08, Code11, Code22, Code24, Code25 | Check23* (`check23`) |
| code24 | [[9216, 4612]] | d = 24 | 1 | `memory/entries/0029_code24/tools/` | 21 | P1, P2, P3, P4, P5, P7, P8, P9, P10, P11, P15, P16, P17 | Minimality, Cuts, Symmetry, Moore, Code03, Code06, Code08, Code11, Code22, Code24 | Check24*, Check24R*, Check06* (`check24`) |
| code25 | [[254, 28]] | d = 20 | 1 | `memory/entries/0030_code25/tools/` | 9 | P1, P4, P8, P22, P23, P24, P25 | Cuts, Code06, Code07, Code08, Code11, Code25 | Check07G* (`check07g`) |
| code26 | [[784, 24]] | d = 24 | 1 | `memory/entries/0031_code26/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code27 | [[576, 12]] | d = 28 | 1 | `memory/entries/0032_code27/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code28 | [[648, 12]] | d = 30 | 1 | `memory/entries/0033_code28/tools/` | code6's rules (C6-R1 … C6-R17) | P1, P2, P3, P4, P5, P6, P7, P8, P9, P10, P15, P16 | Minimality, Cuts, Symmetry, Moore, Check07Sound, Code03, Code06, Code08, Code11, Code22 | Check06v2*, Check06* (`check06v2`) |
| code29 | [[720, 6]] | d = 30 | 1 | `memory/entries/0034_code29/tools/` | 11 | P1, P8, P22, P23, P24 | Check29Geom, Check29Sound, Code06, Code08, Code11 | Check29* (`check29`) |
| code30 | [[576, 28]] | d = 24 | 1 | `memory/entries/0035_code30/tools/` | 11 (C30-R2 … C30-R11 = C29-R2 … C29-R11) | P1, P8, P22, P23, P24 | Check29Geom, Check29Sound, Code06, Code08, Code11 | Check29* (`check29`) |

"Programs" is the memory entry written by the run whose result the paper reports. Notes on two codes:

- **code7.** The polygon programs `proof.cpp`, `hash.cpp` and `repeat.cpp` produced the reported d ≥ 32.
  The review also covers `quota.cpp`. The C7 rule references point to these four files in
  [`programs/code7/`](programs/code7/). The [memory entry](../../memory/entries/0009_code7/tools/)
  contains the prototype `polygon.cpp` and a variant of `repeat.cpp` with a different visiting order,
  `solver.cpp`, which `certify.sh` compiles.
- **code21.** The reported 32 ≤ d ≤ 34 is the result of the run that wrote `memory/entries/0025_code21/`; the
  reviewed programs (`flat_search.cpp`, `covered.cpp`, `lowcoset.cpp`, the fused range program, `flats.py`,
  `flat_geometry.py`, `cover_audit.py`, `verify_fast.cpp`) are in its tools.

## Per code: lemmas and rule labels

Each table lists the lemmas the code's rules use and the labels of the rules in each. A dash means that `rules.json` lists the code under the lemma without a rule label of the review (for P1: the program tests facts about its input, without a separate rule). Rules "not in a lemma" are steps specific to one construction, control flow, or the handling of controls and unrecognised input; the construction-specific steps are covered by the per-family Lean modules or checked at run time.

### code1, code2

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C1-R1 |
| P2 | Closed subsets | C1-R6 |
| P3 | Stabilizer majority | C1-R7 |
| P4 | Even weight | C1-R4 |
| P5 | Symmetry normal form | C1-R8, C1-R10, C1-R14 |
| P7 | Growth along an odd check | C1-R13 |
| P8 | Row-space test | C1-R5 |
| P9 | Counting bound | C1-R11, C1-R12 |
| P13 | Return distance | C1-R23, C1-R24 |
| P14 | Cycle decomposition in slices | C1-R9, C1-R14, C1-R15, C1-R16, C1-R17, C1-R18, C1-R19, C1-R20, C1-R21, C1-R22 |

Not in a lemma: C1-R2 (slice and position coordinates, the grid file); C1-R3 (kernel characterisation).

### code3

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | G-R2 |
| P4 | Even weight | — |
| P5 | Symmetry normal form | G-R1 |
| P6 | Sector exchange | C3-R3 |
| P7 | Growth along an odd check | G-R3, G-R5 |
| P9 | Counting bound | G-R4 |
| P18 | Projection onto a classical factor | C3-R4, C3-R5, C3-R6, C3-R7, C3-R10 |

Not in a lemma: C3-R1 (syndrome side is the product model); C3-R2 (stabilizer side is the full boundary space); C3-R8 (exhaustive minimum by Gray code); C3-R9 (decision rule on the full path); C3-R11 (missing-generator test, controls only); C3-R12 (no short cycle at all, controls only); C3-R13 (fallback to exhaustive search, controls and unrecognised input).

### code4

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | G-R2 |
| P5 | Symmetry normal form | G-R1 |
| P6 | Sector exchange | C4-R3 |
| P7 | Growth along an odd check | G-R3, G-R5 |
| P9 | Counting bound | G-R4 |
| P19 | Parities on disjoint fibres | C4-R6, C4-R7, C4-R8, C4-R9, C4-R10, C4-R13 |

Not in a lemma: C4-R1 (the cell model); C4-R2 (sector Z: the input is the model); C4-R4 (cube rows are orthogonal to edge rows); C4-R5 (the quotient has dimension six); C4-R11 (decision rule on the full path); C4-R12 (missing-cube test, controls only).

### code5

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | G-R2 |
| P4 | Even weight | C5-R14 |
| P5 | Symmetry normal form | G-R1 |
| P6 | Sector exchange | C5-R3 |
| P7 | Growth along an odd check | G-R3, G-R5 |
| P9 | Counting bound | G-R4 |
| P18 | Projection onto a classical factor | C5-R4, C5-R5, C5-R6, C5-R7, C5-R10 |

Not in a lemma: C5-R1 (as C3-R1); C5-R2 (as C3-R2); C5-R8 (as C3-R8); C5-R9 (as C3-R9); C5-R11 (as C3-R11); C5-R12 (as C3-R12); C5-R13 (as C3-R13).

### code6, code14, code15, code16, code17, code18, code19, code20, code26, code27, code28

code14–code20 and code26–code28 use code6's program and rules.

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C6-R1 |
| P2 | Closed subsets | C6-R7 |
| P3 | Stabilizer majority | C6-R6 |
| P4 | Even weight | C6-R2 |
| P5 | Symmetry normal form | C6-R5, C6-R12 |
| P6 | Sector exchange | C6-R4 |
| P7 | Growth along an odd check | C6-R13, C6-R14 |
| P8 | Row-space test | C6-R3 |
| P9 | Counting bound | C6-R14 |
| P10 | Disjoint odd cuts | C6-R16, C6-R17 |
| P15 | Pairing graph and Moore bound | C6-R8, C6-R9, C6-R10, C6-R11 |
| P16 | Shortest root | C6-R15 |

### code7

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | C7-R6 |
| P3 | Stabilizer majority | C7-R5 |
| P4 | Even weight | C7-R18 |
| P5 | Symmetry normal form | C7-R3, C7-R4, C7-R5 |
| P6 | Sector exchange | C7-R19 |
| P7 | Growth along an odd check | C7-R10, C7-R11 |
| P8 | Row-space test | C7-R7 |
| P9 | Counting bound | C7-R8, C7-R9 |
| P10 | Disjoint odd cuts | C7-R11, C7-R12, C7-R13 |
| P15 | Pairing graph and Moore bound | C7-R1, C7-R2 |
| P16 | Shortest root | C7-R4 |
| P25 | Cycle lemma | C7-R15, C7-R16, C7-R17 |
| P26 | Linear labels | C7-R14 |

Not in a lemma: C7-R20 (union over shards and partitions).

### code8

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | — |
| P3 | Stabilizer majority | C8-R4 |
| P4 | Even weight | — |
| P5 | Symmetry normal form | C8-R2, C8-R7, C8-R8 |
| P6 | Sector exchange | C8-R3 |
| P7 | Growth along an odd check | C8-R10 |
| P8 | Row-space test | C8-R19 |
| P12 | Local floors in a slice | C8-R11, C8-R13, C8-R14, C8-R15, C8-R16 |
| P20 | Slices with a shared budget | C8-R17, C8-R18 |
| P21 | Pure slices | C8-R5, C8-R6 |
| P22 | Affine kernels with frozen coordinates | C8-R12 |

Not in a lemma: C8-R1 (cell decomposition of the syndrome); C8-R9 (targets, known masks and the acceptance gate).

### code9

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | — |
| P3 | Stabilizer majority | C9-R4 |
| P4 | Even weight | C9-R14 |
| P5 | Symmetry normal form | C9-R2, C9-R7, C9-R8 |
| P6 | Sector exchange | C9-R3 |
| P7 | Growth along an odd check | C9-R10 |
| P8 | Row-space test | C9-R18 |
| P12 | Local floors in a slice | C9-R11, C9-R13, C9-R15 |
| P20 | Slices with a shared budget | C9-R16, C9-R17 |
| P21 | Pure slices | C9-R5, C9-R6 |
| P22 | Affine kernels with frozen coordinates | C9-R12 |

Not in a lemma: C9-R1 (as C8-R1); C9-R9 (as C8-R9).

### code10

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C10-R1 |
| P2 | Closed subsets | C10-R6 |
| P3 | Stabilizer majority | C10-R5 |
| P4 | Even weight | C10-R2 |
| P5 | Symmetry normal form | C10-R4, C10-R11 |
| P7 | Growth along an odd check | C10-R12, C10-R13 |
| P8 | Row-space test | C10-R3 |
| P9 | Counting bound | C10-R13 |
| P10 | Disjoint odd cuts | C10-R15, C10-R16, C10-R18 |
| P15 | Pairing graph and Moore bound | C10-R7, C10-R8, C10-R9, C10-R10 |
| P16 | Shortest root | C10-R14, C10-R17 |

### code11

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | — |
| P3 | Stabilizer majority | C11-R5 |
| P4 | Even weight | C11-R4, C11-R6, C11-R20 |
| P5 | Symmetry normal form | C11-R2, C11-R11 |
| P6 | Sector exchange | C11-R3 |
| P7 | Growth along an odd check | C11-R13 |
| P8 | Row-space test | C11-R23 |
| P12 | Local floors in a slice | C11-R14, C11-R16, C11-R17, C11-R18, C11-R19 |
| P20 | Slices with a shared budget | C11-R12, C11-R20 |
| P21 | Pure slices | C11-R6, C11-R7 |
| P22 | Affine kernels with frozen coordinates | C11-R10, C11-R15 |
| P23 | Occupancy | C11-R8 |
| P24 | Covering families | C11-R9 |

Not in a lemma: C11-R1 (cell decomposition, as C8-R1); C11-R21 (odd words: root on the two least V rows); C11-R22 (odd words: heavy V block, two singleton U columns).

### code12

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | — |
| P3 | Stabilizer majority | C12-R4 |
| P4 | Even weight | C12-R13 |
| P5 | Symmetry normal form | C12-R2, C12-R7 |
| P6 | Sector exchange | C12-R3 |
| P7 | Growth along an odd check | C12-R9 |
| P8 | Row-space test | C12-R18 |
| P12 | Local floors in a slice | C12-R11, C12-R12, C12-R14 |
| P20 | Slices with a shared budget | C12-R15, C12-R16 |
| P21 | Pure slices | C12-R5, C12-R6 |
| P22 | Affine kernels with frozen coordinates | C12-R10, C12-R23 |
| P23 | Occupancy | C12-R19 |
| P24 | Covering families | C12-R20, C12-R21, C12-R24, C12-R26, C12-R27 |

Not in a lemma: C12-R1 (cell decomposition, as C8-R1); C12-R8 (targets and acceptance gate, as C8-R9); C12-R17 (V-root interaction bound); C12-R22 (peeling); C12-R25 (redundant blocks with meet-in-the-middle).

### code13

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | — |
| P2 | Closed subsets | — |
| P3 | Stabilizer majority | C13-R4 |
| P4 | Even weight | C13-R13 |
| P5 | Symmetry normal form | C13-R2, C13-R7 |
| P6 | Sector exchange | C13-R3 |
| P7 | Growth along an odd check | C13-R9 |
| P8 | Row-space test | C13-R17 |
| P12 | Local floors in a slice | C13-R11, C13-R12, C13-R14 |
| P20 | Slices with a shared budget | C13-R15, C13-R16 |
| P21 | Pure slices | C13-R5, C13-R6 |
| P22 | Affine kernels with frozen coordinates | C13-R10, C13-R21, C13-R25 |
| P23 | Occupancy | C13-R18 |
| P24 | Covering families | C13-R19, C13-R22, C13-R24 |

Not in a lemma: C13-R1 (as C12-R1); C13-R8 (as C12-R8); C13-R20 (as C12-R22); C13-R23 (as C12-R25).

### code21

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C21-R1, C21-R5 |
| P4 | Even weight | C21-R2 |
| P5 | Symmetry normal form | C21-R4 |
| P6 | Sector exchange | C21-R3 |
| P8 | Row-space test | C21-R15 |
| P22 | Affine kernels with frozen coordinates | C21-R10, C21-R11, C21-R12 |
| P24 | Covering families | C21-R9, C21-R16 |
| P27 | Evaluation-code lemma | C21-R6, C21-R7, C21-R8, C21-R14, C21-R16 |

Not in a lemma: C21-R13 (row-occupancy filter of style 6).

### code22

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C22-R1 |
| P2 | Closed subsets | C22-R7 |
| P3 | Stabilizer majority | C22-R6, C22-R16 |
| P4 | Even weight | C22-R2 |
| P5 | Symmetry normal form | C22-R4, C22-R5, C22-R12 |
| P7 | Growth along an odd check | C22-R19 |
| P8 | Row-space test | C22-R3 |
| P9 | Counting bound | C22-R20 |
| P10 | Disjoint odd cuts | C22-R22, C22-R23 |
| P15 | Pairing graph and Moore bound | C22-R8, C22-R9, C22-R10, C22-R11 |
| P16 | Shortest root | C22-R21 |
| P28 | Local improvement | C22-R5, C22-R13, C22-R14, C22-R15, C22-R16, C22-R17, C22-R18 |

### code23

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C23-R1 |
| P2 | Closed subsets | C23-R9, C23-R12 |
| P3 | Stabilizer majority | C23-R8 |
| P5 | Symmetry normal form | C23-R10 |
| P7 | Growth along an odd check | C23-R5 |
| P8 | Row-space test | C23-R12 |
| P9 | Counting bound | C23-R6 |
| P11 | Weighted covering bounds | C23-R7 |
| P20 | Slices with a shared budget | C23-R2 |
| P21 | Pure slices | C23-R3 |

Not in a lemma: C23-R4 (pure search: root by a symmetry of the private layer, two forced first steps); C23-R11 (joining disjoint pieces in cost order).

### code24

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C24-R1 |
| P2 | Closed subsets | C24-R6 |
| P3 | Stabilizer majority | C24-R5 |
| P4 | Even weight | C24-R2 |
| P5 | Symmetry normal form | C24-R4, C24-R13 |
| P7 | Growth along an odd check | C24-R14 |
| P8 | Row-space test | C24-R3 |
| P9 | Counting bound | C24-R15 |
| P10 | Disjoint odd cuts | C24-R19, C24-R20, C24-R21 |
| P11 | Weighted covering bounds | C24-R16 |
| P15 | Pairing graph and Moore bound | C24-R7, C24-R8, C24-R10, C24-R11 |
| P16 | Shortest root | C24-R12, C24-R17, C24-R18 |
| P17 | Small cubic graphs | C24-R9 |

### code25

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C25-R1 |
| P4 | Even weight | C25-R2 |
| P8 | Row-space test | C25-R7, C25-R9 |
| P22 | Affine kernels with frozen coordinates | C25-R5, C25-R6, C25-R9 |
| P23 | Occupancy | C25-R3 |
| P24 | Covering families | C25-R8 |
| P25 | Cycle lemma | C25-R4 |

### code29

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C29-R1 |
| P8 | Row-space test | C29-R7 |
| P22 | Affine kernels with frozen coordinates | C29-R5, C29-R6, C29-R9, C29-R10 |
| P23 | Occupancy | C29-R2 |
| P24 | Covering families | C29-R3, C29-R4 |

Not in a lemma: C29-R8 (split by label; all nonzero classes enumerated; label-free rectangles skipped); C29-R11 (elimination by first-layer patch with local coset bounds).

### code30

code30's program is code29's; C30-R2 … C30-R11 are C29-R2 … C29-R11.

| Lemma | Name | Rules |
|---|---|---|
| P1 | Input facts | C30-R1 |
| P8 | Row-space test | C30-R7 |
| P22 | Affine kernels with frozen coordinates | C30-R5, C30-R6, C30-R9, C30-R10 |
| P23 | Occupancy | C30-R2 |
| P24 | Covering families | C30-R3, C30-R4 |

Not in a lemma: C30-R8 (as C29-R8); C30-R11 (as C29-R11).
