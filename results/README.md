# Results

One file per code, `codeN.json`, with what the agentic solver returned and how far it has been checked:

- `label`, `n`, `k`, `family`; for code1 to code5 the reference distance (`reference_d`, never shown to the agent);
  for code6 to code30 the published bounds (`published`).
- `agent_result`: the lower and upper bounds of the agent's answer and whether they meet (`exact`). As in the paper,
  this is the result of one run per code (a 3-hour budget for code6 to code30).
- `witness`: a nontrivial logical operator of weight equal to the upper bound, as a sector (`X` or `Z`) and the
  sorted list of zero-based qubits in its support. `witness_verified_by_harness` records that the harness checked it
  when the run ended.
- `verification`: the certification level of the lower bound (see below).
- `paper`: the value reported in the paper.

Certification levels of the lower bound:

- **Level 1 (L1)**: the claimed lower bound is machine-checked: the exclusion of every lighter logical operator is
  established by a verified checker (see `../verification/`).
- **Level 2 (L2 ≥ X)**: the rules of the agent's search program are proved, and the program was validated against a
  verified checker up to a weight W′; the checker itself confirms d ≥ X. The agent's larger lower bound rests on the
  validated program.

Every witness was checked again for this release against the files in `../codes/`, with an independent pure-Python
GF(2) program: it has zero syndrome against the opposite-type check matrix, it is not in the row space of the
same-type stabilizers, and its weight equals the reported upper bound. The k in each file was recomputed from the
ranks of `hx` and `hz`. All 30 pass.

Published bounds for code7 are as stated in arXiv:2611.28847 (34 ≤ d ≤ 70); the authors' data file, which was handed
to the agent, gives d ≥ 32. For code14 to code17 the published lower bounds are those listed in QECdb; the challenge
submissions' own certificates, which were handed to the agent, give 26, 26, 24 and 26.

| Code | [[n, k]] | Published | Agent's answer | Paper | Level | Witness |
|---|---|---|---|---|---|---|
| code1 | [[16384, 4142]] | - | d = 32 | d = 32 | L1 | X, weight 32 |
| code2 | [[32768, 8238]] | - | d = 32 | d = 32 | L1 | X, weight 32 |
| code3 | [[7938, 72]] | - | d = 32 | d = 32 | L1 | Z, weight 32 |
| code4 | [[7776, 6]] | - | d = 36 | d = 36 | L1 | Z, weight 36 |
| code5 | [[14450, 128]] | - | d = 40 | d = 40 | L1 | Z, weight 40 |
| code6 | [[1270, 28]] | 24–46 | d = 42 | d = 42 | L1 | Z, weight 42 |
| code7 | [[1270, 260]] | 34–70 | 32 ≤ d ≤ 48 | 32 ≤ d ≤ 48 | L1 | Z, weight 48 |
| code8 | [[875, 35]] | 21–35 | d = 35 | d = 35 | L1 | Z, weight 35 |
| code9 | [[861, 45]] | 23–26 | d = 26 | d = 26 | L1 | X, weight 26 |
| code10 | [[10240, 4108]] | 18–32 | d = 32 | d = 32 | L1 | Z, weight 32 |
| code11 | [[4770, 784]] | 22–50 | d = 46 | d = 46 | L2 ≥ 22 | Z, weight 46 |
| code12 | [[5278, 1456]] | 19–70 | 31 ≤ d ≤ 58 | 31 ≤ d ≤ 58 | L2 ≥ 19 | Z, weight 58 |
| code13 | [[4350, 1200]] | 19–25 | d = 25 | d = 25 | L1 | Z, weight 25 |
| code14 | [[630, 12]] | 30–34 | d = 34 | d = 34 | L1 | Z, weight 34 |
| code15 | [[930, 18]] | 30–36 | d = 36 | d = 36 | L1 | Z, weight 36 |
| code16 | [[558, 10]] | 29–32 | d = 32 | d = 32 | L1 | Z, weight 32 |
| code17 | [[540, 8]] | 28–32 | d = 32 | d = 32 | L1 | Z, weight 32 |
| code18 | [[1152, 4]] | 27–36 | d = 36 | d = 36 | L1 | Z, weight 36 |
| code19 | [[2592, 8]] | 27–36 | d = 36 | d = 36 | L1 | Z, weight 36 |
| code20 | [[864, 4]] | 27–40 | d = 40 | d = 40 | L1 | Z, weight 40 |
| code21 | [[1068, 362]] | 26–84 | 32 ≤ d ≤ 34 | 32 ≤ d ≤ 34 | L2 ≥ 26 | Z, weight 34 |
| code22 | [[28800, 62]] | 18–192 | 54 ≤ d ≤ 144 | 54 ≤ d ≤ 144 | L2 ≥ 38 | Z, weight 144 |
| code23 | [[1200, 240]] | 15–20 | d = 20 | d = 20 | L1 | X, weight 20 |
| code24 | [[9216, 4612]] | 18–24 | d = 24 | d = 24 | L1 | Z, weight 24 |
| code25 | [[254, 28]] | 14–20 | d = 20 | d = 20 | L1 | Z, weight 20 |
| code26 | [[784, 24]] | d ≤ 24 | d = 24 | d = 24 | L1 | Z, weight 24 |
| code27 | [[576, 12]] | d ≤ 32 | d = 28 | d = 28 | L1 | Z, weight 28 |
| code28 | [[648, 12]] | d ≤ 36 | d = 30 | d = 30 | L1 | Z, weight 30 |
| code29 | [[720, 6]] | d ≤ 30 | d = 30 | d = 30 | L1 | X, weight 30 |
| code30 | [[576, 28]] | d ≤ 24 | d = 24 | d = 24 | L1 | X, weight 24 |
