# What backs each lower bound

The agent's upper bounds are explicit logical operators of the stated weight, verified by the harness (for
code3–code5 also in Lean: `code3_attained`, `code4_attained`, `code5_attained`). Its lower bounds are outputs of
search programs that it wrote, and they are checked independently in Lean 4 at one of two levels:

- **Level 1.** A checked direct certificate or an accepting run of a verified checker establishes the full
  reported lower bound.
- **Level 2.** The pruning rules are proved, but the verified checker accepted only at a smaller cutoff W′,
  independently establishing a weaker lower bound; the extension to the reported bound relies on the agent's
  program.

26 codes are at level 1 and four (code11, code12, code21, code22) at level 2. The individual records (one per
checker run, audit, certificate, rule review, input-fact test and known-answer test) are in
`checker_runs.json`; the Lean files are in `lean/QEDVerify/`.

## Per code

"Accepted at W" means: the checker's input test and every job returned `true` at cutoff W in that sector, so by
the soundness theorem the sector has no nontrivial logical operator of weight ≤ W. Theorem names are in
`QEDVerify.<Checker>` (for example `QEDVerify.Check06.check06_sound`).

| Code | [[n, k]] | Reported | Level | Machine-checked lower bound | How it is backed |
|---|---|---|---|---|---|
| code1 | [[16384, 4142]] | d = 32 | 1 | d ≥ 32 | Checker `check01`, theorem `check01_sound` (`Check01Sound.lean`). Accepted in X and Z at W = 26, 28 and 30. Even weight, `check01_even`: W = 30 gives d ≥ 32 |
| code2 | [[32768, 8238]] | d = 32 | 1 | d ≥ 32 | As code1 (same checker and theorems). Accepted in X and Z at W = 26, 28 and 30; even weight gives d ≥ 32 |
| code3 | [[7938, 72]] | d = 32 | 1 | d = 32 | Lean certificate on the input file, no hypotheses left: `code3_dZ_ge`, `code3_dX_ge` (both sectors ≥ 32), `code3_attained` (= 32), `code3_witness` (`Cert03.lean`) |
| code4 | [[7776, 6]] | d = 36 | 1 | d = 36 | Lean certificate on the input file: `code4_dZ_ge`, `code4_dX_ge`, `code4_attained`, `code4_k` (k = 6), `code4_distance` (`Cert04.lean`) |
| code5 | [[14450, 128]] | d = 40 | 1 | d = 40 | Lean certificate on the input file: `code5_dZ_ge`, `code5_dX_ge`, `code5_attained`, `code5_witness` (`Cert03.lean`) |
| code6 | [[1270, 28]] | d = 42 | 1 | d ≥ 42 | Checker `check06`, theorems `check06_sound`, `check06_even`, `check06_distance` (`Check06Sound.lean`). Accepted in Z and in X at W = 40 (both sectors searched directly). Even weight gives d ≥ 42 |
| code7 | [[1270, 260]] | 32 ≤ d ≤ 48 | 1 | d ≥ 32 | Checker `check07`, theorems `check07_sound_parts`, `check07_even`, `check07_distance_exchange` (`Check07Sound.lean`). Accepted in Z at W = 30. Sector X by the sector exchange: the permutation is tested on the file (`checkExchange`). Even weight gives d ≥ 32 |
| code8 | [[875, 35]] | d = 35 | 1 | d ≥ 35 | Checker `check08v2`, theorem `check08v2_sound` (`Check08v2Sound.lean`). Accepted in Z and in X at W = 34. No even-weight step. (The first-generation checker `check08`, `check08_sound`, also accepted both sectors at W = 20) |
| code9 | [[861, 45]] | d = 26 | 1 | d ≥ 26 | Checker `check08`, theorem `check08_sound` (`Check08Sound.lean`). Accepted in Z and in X at W = 25. No even-weight step |
| code10 | [[10240, 4108]] | d = 32 | 1 | d ≥ 32 | Checker `check06`, theorems `check06_sound`, `check06_even` (`Check06Sound.lean`). Accepted in Z and in X at W = 30. Even weight gives d ≥ 32 |
| code11 | [[4770, 784]] | d = 46 | 2 (W′ = 20) | d ≥ 22. The agent's program claims d ≥ 46 | Checker `check11`, theorem `check11_sound` (`Check11Sound.lean`). Accepted in Z at W = 16 and 20. Sector X by `check11_exchange` (`Check11Exch.lean`; the exchange is tested on the file by `checkExch11`). So no logical of weight ≤ 20. Even weight: every qubit lies in 5 or 9 checks of each type (odd column degree), so every logical has even weight (`even_wt_of_odd_degrees`, `Code11.lean`; this step is a separate lemma, not part of `check11_sound`). Hence d ≥ 22 |
| code12 | [[5278, 1456]] | 31 ≤ d ≤ 58 | 2 (W′ = 18) | d ≥ 19. The agent's program claims d ≥ 31 | Checker `check11`, theorem `check11_sound`. Accepted in Z at W = 12 and 18. Sector X by `check11_exchange`. No even-weight step |
| code13 | [[4350, 1200]] | d = 25 | 1 | d ≥ 25 | Checker `check11`, theorem `check11_sound`. Accepted in Z at W = 16 and 24. Sector X by `check11_exchange` (`checkExch11` true on the file). No even-weight step |
| code14 | [[630, 12]] | d = 34 | 1 | d ≥ 34 | Checker `check06` (generation 1), theorem `check06_sound_parts`. Accepted in Z and in X at W = 32. Even weight (column degree 3, tested by `checkInput`) gives d ≥ 34 |
| code15 | [[930, 18]] | d = 36 | 1 | d ≥ 36 | As code14. Accepted in Z and in X at W = 34; even weight |
| code16 | [[558, 10]] | d = 32 | 1 | d ≥ 32 | As code14. Accepted in Z and in X at W = 30; even weight |
| code17 | [[540, 8]] | d = 32 | 1 | d ≥ 32 | Checker `check06v2` (generation 2, torus translations), theorem `check06v2_sound_parts` (`Check06v2Sound.lean`). Accepted in Z and in X at W = 30; even weight (column degree 3) |
| code18 | [[1152, 4]] | d = 36 | 1 | d ≥ 36 | As code17. Accepted in Z and in X at W = 34; even weight |
| code19 | [[2592, 8]] | d = 36 | 1 | d ≥ 36 | As code17. Accepted in Z and in X at W = 34; even weight |
| code20 | [[864, 4]] | d = 40 | 1 | d ≥ 40 | As code17. Accepted in Z and in X at W = 38; even weight |
| code21 | [[1068, 362]] | 32 ≤ d ≤ 34 | 2 (W′ = 24) | d ≥ 26. The agent's programs claim d ≥ 32 | Checker `check21`, theorem `check21_sound` (`Check21Sound.lean`; valid for W ≤ 28). Accepted in Z and in X at W = 20, 22 and 24, so no logical of weight ≤ 24. Even weight: the primary rows partition the qubits (tested on the file by the checker's `checkInput`), so the all-ones vector is a sum of checks and every logical has even weight (`even_wt_of_ones_check`, `Cuts.lean`, with `isCheck_ones_of_partition`, `Code06.lean`; a separate lemma, not part of `check21_sound`). Hence d ≥ 26 |
| code22 | [[28800, 62]] | 54 ≤ d ≤ 144 | 2 (W′ = 36) | d ≥ 38. The agent's program claims d ≥ 54 | Checker `check06`, theorems `check06_sound_parts`, `check06_even`. Accepted in Z and in X at every even W from 6 to 36. Even weight (column degree 3) gives d ≥ 38 |
| code23 | [[1200, 240]] | d = 20 | 1 | d ≥ 20 | Checker `check23` (generic DPLL search), theorem `check23_sound` (`Check23Sound.lean`). Accepted in Z and in X at W = 19. No even-weight rule holds for this code (column degrees 3 and 6) |
| code24 | [[9216, 4612]] | d = 24 | 1 | d ≥ 24 | Checker `check24`, run on a relabelled copy of the file in which the symmetry used is the fibre shift; `check24_relabel` and `check24_relabel_distance` (`Check24R.lean`) carry the bound back to the original file (the relabelling is tested by `relabelOK`). Accepted in Z and in X at every even W from 6 to 22. Even weight (column degree 3) gives d ≥ 24 |
| code25 | [[254, 28]] | d = 20 | 1 | d ≥ 20 | Checker `check07g`, theorems `check07g_sound_parts`, `check07g_distance` (`Check07GSound.lean`). Accepted in Z and in X at W = 18. Even weight from the odd column degree 5 (`check07g_even`; there is no covering class) gives d ≥ 20 |
| code26 | [[784, 24]] | d = 24 | 1 | d ≥ 24 | Checker `check06v2`, theorem `check06v2_sound_parts`. Accepted in Z and in X at W = 22 (with even weight, d ≥ 24) and at W = 23 (d ≥ 24 by the jobs alone) |
| code27 | [[576, 12]] | d = 28 | 1 | d ≥ 28 | As code26. Accepted in Z and in X at W = 26 (with even weight) and at W = 27 |
| code28 | [[648, 12]] | d = 30 | 1 | d ≥ 30 | As code26. Accepted in Z and in X at W = 28 (with even weight) and at W = 29 |
| code29 | [[720, 6]] | d = 30 | 1 | d ≥ 30 | Checker `check29` (patch cover), theorem `check29_sound` (`Check29Sound.lean`). Accepted in Z and in X at W = 29. No even-weight step |
| code30 | [[576, 28]] | d = 24 | 1 | d ≥ 24 | Checker `check29`, theorem `check29_sound`. Accepted in Z and in X at W = 23. No even-weight step |

Where the reported value is exact (d = …), the matching upper bound is the agent's logical operator of that weight.


## How the pieces combine

**Soundness theorem.** For each checker, Lean proves: if the input test (`checkInput` and its variants) returns
`true` on the file and every job returns `true` at cutoff W in a sector, that sector has no nontrivial logical
operator of weight ≤ W. Everything the theorem needs about the code (commutation `hx·hzᵀ = 0`, column degrees, a
covering class, a symmetry, an exchange permutation) is tested on the file by the input test, not assumed. The
executable that ran is compiled from the very definitions the theorem is about.

**Sector exchange.** Where only one sector was searched (code7, code11–code13), a permutation of the qubits that
maps the rows of `hx` onto the rows of `hz` and conversely is tested on the file, and a proved theorem
(`check07_distance_exchange`, `check11_exchange`) transfers the exclusion to the other sector. For code14–code20
and code26–code28 the exchange was also tested (`exchange_sound`, `Check06v2Exch.lean`), but both sectors were run
directly.

**Even weight.** If the all-ones vector is a sum of checks (a class of checks partitions the qubits, or every
qubit lies in an odd number of checks), every logical operator has even weight, so excluding all weights ≤ W for
even W gives d ≥ W + 2 (lemma P4 of `rules/RULES.md`). For most checkers this step is part of the checker's own
theorem (`check01_even`, `check06_even`, `check06v2_even`, `check07_even`, `check07g_even`), with the hypothesis
tested by the input test. For code11 and code21 it is a separate proved lemma applied to a fact about the file
(see the table).

**Audits.** Every checker run behind a bound in the table, except code9's, was audited after it finished
(`audit` records in `checker_runs.json`): the binary and the input are the recorded ones, the input test is
`true`, every job required by the theorem is present in the run's ledger with verdict `true`, and a sample of jobs
re-run with the same binary gave identical verdicts and node counts. code9's two runs at W = 25 have no separate
audit record; their own records give a complete tally (every job `true`, none missing).

**Known-answer tests.** Before its runs each checker was shown to return `false` where a logical operator of
weight ≤ W exists (planted controls, sibling codes of known distance, the agent's own operator at the claimed
distance), and its input test to reject altered copies of the file (`known-answer` records; for `check11` and
`check21` the sanity records `code13/check11-sanity` and `code21/checker-sanity`, filed with the checker runs).

**What is trusted at level 1.** The Lean kernel for the theorems; for the verified checkers also the Lean
compiler and runtime that evaluated the input test and the jobs natively (including the JSON parser), and that
the ledger is the output of the recorded binary; for the certificates also the compiled evaluation behind
`native_decide` (one named axiom per use). In every case, that the file given to Lean is the input of the agent's
run: `input_sha256` in `checker_runs.json` is the SHA-256 of that file. Nothing at level 1 depends on the agent's
C++.

## Level 2: what is and is not covered

For code11, code12, code21 and code22 the bound d ≥ W′ + 1 (or W′ + 2 with even weight) is machine-checked as in
level 1. Above W′ the bound rests on the agent's program, supported by:

- (a) every pruning rule of the program proved in Lean (`rules/RULES.md`, `rules/BY_CODE.md`);
- (b) a review of the program by a separate model, rule by rule, with each rule located in the code and its
  hypotheses checked against the input;
- (c) the verified checker accepted up to W′;
- (d) the agent's program agreeing with the checker at every weight up to W′, job by job, node counts included;
- (e) the agent's run at the claimed weight reproduced from the archived sources, with the same counts;
- (f) the rules and branches exercised below W′ listed, and explicitly those that were not.

The four codes meet these only in part. The known weak points:

- **code11, code12.** The checker and the agent's program enumerate different objects (the checker re-derives the
  cover of pure words), so (d) holds by verdict, not job by job. (e) is not met: code11's exclusion at weight 44
  was assembled from runs started by hand, and one part of code12's weight-30 exclusion used a source that is not
  archived; neither was reproduced.
- **code21.** The checker's theorem holds for W ≤ 28 only (it uses the evaluation-code lemma for at most 14
  events), so it cannot reach the claim. (d) holds by verdict at the weights compared. (e) is met: the decisive
  run was reproduced in all of its ranges. (f): the program's step for large triples, which needs 15 events in a
  flat, and the program's own cover tables are not exercised at W ≤ 24.
- **code22.** Level 1 holds up to d ≥ 38. (d) holds by verdict and by the number of root polygons; (e) is met:
  the run at weight 52 was reproduced exactly in both sectors.
  (f): the priced spoke trees (lemma P28, rule C22-R18) never fire below weight 40, so the comparison up to
  W′ = 36 does not exercise them.

In general, level 2 cannot exclude a fault in the agent's C++ that shows only above W′: a rule or branch that
never fires at lower weight, or a capacity limit reached only at depth. For such paths the evidence is the proof
of the rule (a), the review (b) and the agent's planted controls, not the comparison (d). This is why level 2 is
reported separately and never called certified.
