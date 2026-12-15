# Verification of the lower bounds

An upper bound d ≤ D is an explicit logical operator of weight D: anyone can check it (the operators are in
`../results/`). A lower bound d ≥ D comes from an exhaustive search written by the agent, and two things can go
wrong there: an unsound pruning rule, or a correct rule implemented wrongly. Both can hide a lighter logical
operator without any sign. This folder holds the independent checks of both:

1. **Pruning rules.** Every pruning rule in the agent's final programs was extracted with its file and line, stated
   as a mathematical claim, reviewed by a separate model, and proved in Lean 4. About 330 rules are covered by 28
   lemmas, P1–P28 (P1 lists the facts about the input that the others assume; these are tested on each file).
2. **Verified checkers.** For the codes where it is feasible, the lower-bound search was implemented again in Lean,
   independently of the agent's C++, with a proof that the checker is sound: if its input test and every job
   return `true` at cutoff W, the code has no nontrivial logical operator of weight ≤ W. The checkers are compiled
   and run on the input files. For code3–code5 the distance follows from theorems about the code's construction,
   proved in Lean and evaluated on the input files (certificates).

## Two levels

| Level | Meaning | Codes |
|---|---|---|
| **1** | a checked certificate, or a verified checker that accepted at the claimed cutoff, establishes the full reported lower bound | 26 codes |
| **2** (≥ x) | the pruning rules are proved, but the verified checker accepted only at a smaller cutoff, which establishes d ≥ x independently; the rest of the reported bound relies on the agent's program, which was validated against the verified checker | code11 (≥ 22), code12 (≥ 19), code21 (≥ 26), code22 (≥ 38) |

25 of the 26 exact distances are at level 1; code11 (d = 46) is at level 2. `LEVELS.md` gives, for every code, the
machine-checked bound, the theorem and checker behind it, and the cutoffs at which the checker accepted.

## Contents

| Path | Content |
|---|---|
| [`LEVELS.md`](LEVELS.md) | what backs each lower bound, code by code; how the parts combine; what is trusted |
| [`rules/RULES.md`](rules/RULES.md) | the 28 lemmas P1–P28: statement, hypotheses to test on the file, the Lean theorems, the rules and programs that use each |
| [`rules/BY_CODE.md`](rules/BY_CODE.md) | per code: programs, rules reviewed, lemmas used, Lean modules, checker or certificate |
| `rules/rules.json`, `rules/verification.json` | the same, machine-readable |
| [`rules/programs/code7/`](rules/programs/code7/) | the four programs cited in the review of code7 |
| [`rules/LEAN_MODULES.md`](rules/LEAN_MODULES.md) | every module of the Lean project and what it proves |
| [`lean/`](lean/) | the Lean 4 project `QEDVerify`: rule lemmas, verified checkers with their soundness theorems, certificates for code3–code5; build and axiom audit in [`lean/README.md`](lean/README.md) |
| [`checkers/`](checkers/) | the driver that runs a verified checker on every job and forms the verdict (`run_check.py`), the list of the paper's checks (`paper_checks.json`), and tests of the input files; see [`checkers/README.md`](checkers/README.md) |
| `checker_runs.json` | results of checker runs, audits, certificates, rule reviews, input-fact and known-answer tests |
| [`tutorial/`](tutorial/) | a small verified search with its soundness proof, as an introduction to how the checkers are built |

## Reproducing

Build the Lean project and audit its axioms (needs `elan`; Mathlib's prebuilt files are downloaded):

```bash
cd verification/lean && lake exe cache get
```

The full build command, which also builds every checker executable, and the axiom audit are in
`lean/README.md`. The proofs use only Lean's three standard axioms; the certificates for code3–code5 add
`native_decide` (they evaluate functions on the embedded input files), and no other module uses it.

Check that the input files are the codes of the paper, from the release root:

```bash
python3 verification/checkers/compare_inputs.py
```

```bash
python3 verification/checkers/input_facts.py
```

Re-run the check behind one code's bound:

```bash
python3 verification/checkers/run_check.py paper code26 --out runs --nproc 8
```

```bash
python3 verification/checkers/run_check.py plan
```

`plan` prints the commands for all codes. Some checks are small (those of code25 and code26 were re-run in full for
this release on 8 cores); others, such as those of code1, code2, code7, code11 and code22, are large searches that
need many cores. The verdict is `ACCEPTED` only if the input test and every job returned `true`, which is the
hypothesis of the soundness theorem.

## What is trusted

The theorems rely on the Lean kernel. The checker executables and `native_decide` certificates also rely on
the Lean compiler and runtime, including the JSON parser. The input must match the code under study.
[`compare_inputs.py`](checkers/compare_inputs.py) compares the qubit count and check matrices in the Lean
copies with those in [`codes/`](../codes/). Level 1 is independent of the agent's programs. At level 2
the part of the bound above the checker's cutoff rests on them.
