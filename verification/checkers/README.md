# Re-running the verified checkers

The lower bounds of the paper that rest on a search are machine-checked by **verified checkers**:
programs written in Lean 4 (`verification/lean/QEDVerify/Check*.lean`), each with a Lean proof that
its answer is right, compiled to native executables and run on every job of the search. This folder
holds what is needed to run them again: a driver (`run_check.py`), the list of the paper's checks
(`paper_checks.json`), one input file (`inputs/code7_exchange.txt`), and two tests of the input files
(`input_facts.py`, `compare_inputs.py`).

All commands below are run from the release root (the folder that holds `codes/` and
`verification/`).

## What a checker run proves

Every checker comes with a soundness theorem of the form

```
theorem checkNN_sound (f : CodeFile) (W : ℕ) (sec : Sec)
    (hin   : checkInput f sec = true)
    (hjobs : ∀ j < numJobs f W sec, checkJob f W sec j = true) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) _).IsLogical v → W < wt v
```

`f` is the code file as Lean's JSON parser reads it (only the fields `n`, `hx`, `hz`), `sec` the
sector (`Z`: operators of Z type, syndrome rows `hx`, stabilizer rows `hz`; `X`: the reverse),
`W` the cutoff. `IsLogical v` (`QEDVerify/Basic.lean`) says that `v` has zero syndrome and is not a
sum of stabilizer rows; `wt v` is its weight. So:

> If the checker's input test is true and every job `j < numJobs` returns `true` at cutoff `W`, the
> sector has no nontrivial logical operator of weight `≤ W`, i.e. `d_sec ≥ W + 1`.

`checkInput` tests on the file every property of the code that the search rules use (commutation
`hx·hzᵀ = 0`, row and column structure, the symmetries the search exploits, …); nothing about the
code is a hypothesis of the theorem. `checkJob` is an ordinary Lean function, and the executable
prints, for each job it runs, exactly the value of `checkJob` (the `"verdict"` field of its JSON
line). A bug in the search can make a job print `false` or run forever; it cannot make it print a
wrong `true`, because `true` is what the theorem is about. What remains trusted is the Lean kernel
(for the theorem), the Lean compiler and runtime including its JSON parser (for the executable), and
that the file given to the checker is the code in question (see "Input files").

Variants:

* **Short-polygon checkers** (`check06`, `check06v2`, `check07`, `check07g`, `check24`) take a job
  depth `D`, and a job may be split: run in `R` parts `r = 0 … R−1` at split depth `E`. The
  hypothesis is then `JobParts`: every job is true as a whole, or all `R` parts of one split
  `(E, R)` are true. A job run with a node budget `B > 0` may give up (`"aborted": true`); such a
  line proves nothing.
* **Even cutoffs.** Where the input test also establishes that every zero-syndrome operator has even
  weight, a second theorem turns an even cutoff `W` into `d_sec ≥ W + 2` (column "even W" below).
* **One sector plus an exchange.** `check07_distance_exchange` and `check11_exchange` give the X
  sector from the Z-sector jobs and a tested permutation that exchanges the two row sets.
* **Relabelling.** `check24_relabel` moves the bound from a relabelled copy of the file (on which
  `check24` runs) to the original file, given `relabelOK` (tested by `check24r`).

| Target | Theorem (namespace `QEDVerify`) | File | Even W | Other |
|---|---|---|---|---|
| `check01` | `Check01.check01_sound` | `Check01Sound.lean` | `Check01.check01_sound_succ` | |
| `check06` | `Check06.check06_sound_parts` | `Check06Sound.lean` | `Check06.check06_distance` | |
| `check06v2` | `Check06v2.check06v2_sound_parts` | `Check06v2Sound.lean` | `Check06v2.check06v2_distance` | |
| `check07` | `Check07.check07_sound_parts` | `Check07Sound.lean` | `Check07.check07_distance` | `Check07.check07_distance_exchange` |
| `check07g` | `Check07.G.check07g_sound_parts` | `Check07GSound.lean` | `Check07.G.check07g_distance` | `Check07.G.check07g_distance_exchange` |
| `check08` | `Check08.check08_sound` | `Check08Sound.lean` | | |
| `check08v2` | `Check08v2.check08v2_sound` | `Check08v2Sound.lean` | | |
| `check11` | `Check11.check11_sound` | `Check11Sound.lean` | `Code11.even_wt_of_odd_degrees` (separate lemma; needs odd column degrees, not tested by the checker) | `Check11.check11_exchange` (`Check11Exch.lean`) |
| `check21` | `Check21.check21_sound` (needs `W ≤ 28`) | `Check21Sound.lean` | `even_wt_of_ones_check` with `Code06.isCheck_ones_of_partition` (separate lemmas; the partition is tested by `checkInput`) | |
| `check23` | `Check23.check23_sound` | `Check23Sound.lean` | | |
| `check24`, `check24r` | `Check24.check24_relabel`; `Check24.check24_sound_parts` on an unrelabelled file | `Check24R.lean`, `Check24Sound.lean` | `Check24.check24_relabel_distance` | |
| `check29` | `Check29.check29_sound` | `Check29Sound.lean` | | |

Each file in the table ends with `#print axioms` lines for its theorems; building it lists their
axioms, which must be `propext`, `Classical.choice` and `Quot.sound` only (no `sorryAx`, no
`native_decide`).

## Building the checkers

The executables are targets of the Lake project in `verification/lean` (Lean 4.36.0, Mathlib
v4.36.0; see `verification/lean/README.md`). The checker programs import only Lean core and `Std`;
the soundness modules import Mathlib.

```bash
cd verification/lean
lake exe cache get        # Mathlib's prebuilt files; without it Mathlib is compiled from source
lake build check01 check06 check06v2 check07 check07g check08 check08v2 check11 check21 check23 check24 check24r check29
lake build QEDVerify.Check01Sound QEDVerify.Check06Sound QEDVerify.Check06v2Sound QEDVerify.Check07Sound \
  QEDVerify.Check07GSound QEDVerify.Check08Sound QEDVerify.Check08v2Sound QEDVerify.Check11Sound \
  QEDVerify.Check11Exch QEDVerify.Check21Sound QEDVerify.Check23Sound QEDVerify.Check24Sound \
  QEDVerify.Check24R QEDVerify.Check29Sound
cd ../..
```

The binaries land in `verification/lean/.lake/build/bin/`; `run_check.py` looks for them there
(or in the directory named by the environment variable `QED_BIN_DIR`, or the file given by `--bin`).
The second `lake build` checks the proofs and prints the axiom lists.

## Input files

The checkers read only `n`, `hx`, `hz` of a JSON file, so any file with the same three fields
gives the same jobs and verdicts. The paper's checks use the solver's input files,
`codes/bench5/code1..5.json` and `codes/open/code6..30.json`, except code24 (below).

`verification/lean/data/` holds copies of most of these files with only `schema`, `name`, `n`, `hx`
and `hz` (the certificates `Cert03.lean` and `Cert04.lean` embed three of them). Run the following
command from the repository root to compare the check matrices with those in `codes/`.

```bash
python3 verification/checkers/compare_inputs.py        # n, hx, hz equal, file by file
```

code24 is checked on `verification/lean/data/code24r.json`, a relabelled copy in which the code's
symmetry becomes the fibre shift that `check24` uses, with the permutation
`verification/lean/data/code24r_pi.txt`; `check24r` tests that the copy is a relabelling of
`codes/open/code24.json`, and `check24_relabel` transfers the bound. code7's X sector uses the
permutation `inputs/code7_exchange.txt` (tested by `checkExchange`; it is untrusted input).

`input_facts.py` tests on the input files the facts the reviewed rules need: `hx·hzᵀ = 0`, rows
without repeated qubits and in range, and for code8, code9, code11–13 that transposing the fibre
arrays exchanges the two row sets.

```bash
python3 verification/checkers/input_facts.py                  # all 30 codes; prints ALL OK
python3 verification/checkers/input_facts.py code6 code25     # some of them
```

## Running a check: `run_check.py`

```bash
python3 verification/checkers/run_check.py paper code26 --out runs --nproc 8
```

runs the check(s) behind the paper's bound for one code, as listed in `paper_checks.json`, each into
`runs/<code>-<checker>-<sector>-<W>/`, and prints the verdict. `plan` prints the equivalent explicit
commands:

```bash
python3 verification/checkers/run_check.py plan            # all codes
python3 verification/checkers/run_check.py plan code7
```

The general form is

```
python3 verification/checkers/run_check.py run CHECKER CODEFILE X|Z W --out DIR [--D D] [--nproc N]
        [--chunks C] [--budget B] [--split E R] [--parts-jobs J1,J2,...] [--parts J:E:R,...]
        [--parts-file FILE] [--sample K] [--exchange PIFILE] [--relabel ORIGINAL PIFILE]
python3 verification/checkers/run_check.py input   CHECKER CODEFILE X|Z W [--D D]
python3 verification/checkers/run_check.py verdict DIR
```

What it does:

1. Asks the checker for its input test and its number of jobs (`input` / `info`).
2. Cuts the jobs `0 … numJobs−1` into `C` interleaved chunks (chunk `c` holds `c, c+C, c+2C, …`;
   default `C = 8·N`) and runs at most `N` plain processes at a time at `nice -n 19` (`--nice`).
   A chunk counts as finished only if the checker printed one line for every job it was given; it is
   then stored as `DIR/out/<chunk>.jsonl.gz` (one JSON line per job, as the checker printed it).
   Running the same command again resumes; a different command on the same `DIR` is refused.
3. Short-polygon checkers: jobs that gave up at the budget `B`, and the jobs named by `--parts-jobs`
   (with `--split E R`), `--parts` or `--parts-file` (lines `JOB E R`), are run in `R` parts at split
   depth `E` without node limit. Named jobs are skipped in the whole-job phase.
4. Writes `DIR/run.json` (parameters, the checker's input line, the SHA-256 of the binary and of the
   input file) and `DIR/verdict.json`, and prints the verdict.

`--budget`, `--split`, `--parts…` and `--chunks` only change how the work is cut; the theorem's
conclusion is the same. `--sample K` runs only the jobs `j` with `j % K == 0` (a quick test; the
result is then INCOMPLETE unless a job is false).

### Reading the verdict

`verdict.json` has `numJobs`, `jobs_true` (jobs covered by a `true` line, or by all parts of a split),
`jobs_false`, `checkInput`, the theorem, and `result`:

* **ACCEPTED** — the input test is true and every job `j < numJobs` is true (with `--relabel`: also
  `relabelOK`, equal `n`, and the input test on the original file). This is exactly the hypothesis
  of the theorem; `conclusion` then states the bound: `d_sec ≥ W + 1`, and `d_sec ≥ W + 2` where the
  even-weight theorem applies and `W` is even, and for `check07`/`check07g` with `--exchange` or for
  `check11` in sector Z the consequence for sector X.
* **REJECTED** — some job printed `false` without giving up at a node limit. No bound follows (a
  job may be false because a light logical exists, or because the checker could not close a branch).
* **INCOMPLETE** — anything else: jobs missing, the input test false, or a required extra test
  missing or false. No bound follows.

A single job can always be run by hand; the line it prints is the value of `checkJob` for that job
(`"verdict": true|false`), followed by counters. The commands are listed per checker below; `BIN`
stands for `verification/lean/.lake/build/bin`.

## The paper's checks

`paper_checks.json` lists, for every code, the run(s) behind its machine-checked lower bound. Which
of these bounds equal the claimed distance (level 1) and which validate the solver's program up to a
lower weight W′ (level 2) is explained in `verification/LEVELS.md`.

| Code | Checker | Sectors | W | D | What the theorem gives |
|---|---|---|---|---|---|
| code1, code2 | `check01` | X, Z | 30 | | d ≥ 32 (even W) |
| code3, code5 | — | | | | `Cert03.lean`: d = 32, d = 40 (Lean certificates on the files, no checker) |
| code4 | — | | | | `Cert04.lean`: d = 36 |
| code6 | `check06` | X, Z | 40 | 3 | d ≥ 42 |
| code7 | `check07` | Z, X by exchange | 30 | 3 | d ≥ 32 (even W) |
| code8 | `check08v2` | X, Z | 34 | | d ≥ 35 |
| code9 | `check08` | X, Z | 25 | | d ≥ 26 |
| code10 | `check06` | X, Z | 30 | 2 | d ≥ 32 |
| code11 | `check11` | Z, X by exchange | 20 | | no logical of weight ≤ 20; with the odd column degrees (5 and 9) and `Code11.even_wt_of_odd_degrees`, d ≥ 22 (level 2, W′ = 20) |
| code12 | `check11` | Z, X by exchange | 18 | | d ≥ 19 (level 2, W′ = 18) |
| code13 | `check11` | Z, X by exchange | 24 | | d ≥ 25 |
| code14, code15, code16 | `check06` | X, Z | 32, 34, 30 | 3 | d ≥ 34, 36, 32 |
| code17, code18, code19, code20 | `check06v2` | X, Z | 30, 34, 34, 38 | 2 | d ≥ 32, 36, 36, 40 |
| code21 | `check21` | X, Z | 24 | | no logical of weight ≤ 24; with the partition by primary rows (tested by `checkInput`) and `even_wt_of_ones_check`, d ≥ 26 (level 2, W′ = 24) |
| code22 | `check06` | X, Z | 36 | 1 | d ≥ 38 (level 2, W′ = 36) |
| code23 | `check23` | X, Z | 19 | | d ≥ 20 |
| code24 | `check24` + `check24r` | X, Z | 22 | 1 | d ≥ 24 |
| code25 | `check07g` | X, Z | 18 | 3 | d ≥ 20 |
| code26, code27, code28 | `check06v2` | X, Z | 22, 26, 28 | 2 | d ≥ 24, 28, 30 |
| code29, code30 | `check29` | X, Z | 29, 23 | | d ≥ 30, 24 |

(code26–28 were also run at the odd cutoffs 23, 27, 29, which give the same bounds without the
even-weight step: `run_check.py run check06v2 codes/open/code26.json Z 23 --D 2 --budget 20000000
--split 8 1024 --out …`.) The runs differ greatly in size; code25 and code26 are small and a good
first test, while code1, code2, code6, code7, code8, code10, code11 and code21 are large.

## The checkers one by one

### `check01` — slices and cycles (code1, code2)

* Theorem `QEDVerify.Check01.check01_sound` (`Check01Sound.lean`); for even `W`,
  `check01_sound_succ` gives `d ≥ W + 2` (every zero-syndrome operator has even weight,
  `check01_even`). Build: `lake build check01 QEDVerify.Check01Sound`.
* Jobs: the roots of the two-slice search (a pair of slices and an anchored least position) and of
  the cycle search (a slice, an anchored position of a shortest cycle, its length); `numJobs` is
  printed in the first line of every run. Command line: `check01 FILE X|Z W FIRST STRIDE [LEDGER]`
  runs the jobs `FIRST, FIRST+STRIDE, …`; the first line is the input test (`"input"`) and the job
  count (`"jobs"`); the exit status is 3 if the input test is false.
* One job: `BIN/check01 codes/bench5/code1.json X 30 0 1000000000`
* Full check: `python3 verification/checkers/run_check.py paper code1 --out runs --nproc 16`
  (or `run check01 codes/bench5/code1.json X 30 --out runs/code1-X-30`, and the same for `Z`).

### `check06` — short polygons, column degree 3 (code6, code10, code14–16, code22)

* Theorem `QEDVerify.Check06.check06_sound_parts` (`Check06Sound.lean`); even `W`:
  `check06_distance`. Build: `lake build check06 QEDVerify.Check06Sound`.
* Jobs: the states of the root enumeration (chordless polygons, one canonical name per orbit of the
  fibre shift) after `D` expansion steps, or a polygon that closes earlier; each job grows its roots
  with verified pruning (stabilizer majority, cuts, third hits), an untrusted oracle proposing every
  step. A job may be split into `R` parts at depth `E`.
* Command line: `check06 FILE X|Z W D input`; `… run FROM TO STEP DONE BUDGET` (jobs
  `FROM, FROM+STEP, …` below `TO`, skipping those listed in the file `DONE`, `-` for none);
  `… part JOB E R RFROM RTO RSTEP DONE BUDGET`.
* One job: `BIN/check06 codes/open/code10.json Z 30 2 run 0 1 1 - 0`
* Full check: `python3 verification/checkers/run_check.py paper code6 --out runs --nproc 16` (also
  code10, code14, code15, code16, code22; `plan` shows `--D`, `--budget`, `--split`, `--parts-jobs`).

### `check06v2` — short polygons with two-dimensional translations (code17–20, code26–28)

* Theorem `QEDVerify.Check06v2.check06v2_sound_parts` (`Check06v2Sound.lean`); even `W`:
  `check06v2_distance`. Build: `lake build check06v2 QEDVerify.Check06v2Sound`.
* Jobs and command line as `check06`; the only change is the canonical test of a root polygon, which
  also uses the second translation of the bivariate bicycle codes (`checkInput` tests both).
* One job: `BIN/check06v2 codes/open/code26.json Z 22 2 run 0 1 1 - 0`
* Full check: `python3 verification/checkers/run_check.py paper code26 --out runs --nproc 8`

### `check07` — short polygons, column degree ≥ 3 (code7)

* Theorem `QEDVerify.Check07.check07_sound_parts` (`Check07Sound.lean`); even `W`:
  `check07_distance`; sector X from the sector-Z jobs: `check07_distance_exchange`, which needs
  `checkExchange` on a permutation exchanging the row sets of `hx` and `hz`. Build:
  `lake build check07 QEDVerify.Check07Sound`.
* Jobs as `check06`, for any column degree, with a covering class of checks (even weights).
  Command line as `check06`, plus `check07 FILE Z W D exchange PIFILE`.
* One job: `BIN/check07 codes/open/code7.json Z 30 3 run 0 1 1 - 0`; the exchange test:
  `BIN/check07 codes/open/code7.json Z 30 3 exchange verification/checkers/inputs/code7_exchange.txt`
* Full check (sector Z with the exchange test; 60 heavy jobs in 16 parts each):
  `python3 verification/checkers/run_check.py paper code7 --out runs --nproc 16`

### `check07g` — `check07` with the input test "covering class or odd column degree" (code25)

* Theorem `QEDVerify.Check07.G.check07g_sound_parts` (`Check07GSound.lean`); even `W`:
  `check07g_distance`. The `Check07G*.lean` proof files are copies of the `Check07*` files in the
  namespace `QEDVerify.Check07.G`. Build: `lake build check07g QEDVerify.Check07GSound`.
* Jobs and command line as `check07`.
* One job: `BIN/check07g codes/open/code25.json Z 18 3 run 0 1 1 - 0`
* Full check: `python3 verification/checkers/run_check.py paper code25 --out runs --nproc 8`

### `check08` — slices with a shared budget (code9; code8 at lower cutoffs)

* Theorem `QEDVerify.Check08.check08_sound` (`Check08Sound.lean`). Build:
  `lake build check08 QEDVerify.Check08Sound`.
* Jobs: the root states of the slice search (active set of slices, root slice, least and
  second-least position), listed by `check08 FILE X|Z W jobs`. Command line:
  `check08 FILE X|Z W info|input|run LO HI [STEP]`.
* One job: `BIN/check08 codes/open/code9.json Z 25 run 0 1`
* Full check: `python3 verification/checkers/run_check.py paper code9 --out runs --nproc 16`

### `check08v2` — slices with a shared budget, generation 2 (code8)

* Theorem `QEDVerify.Check08v2.check08v2_sound` (`Check08v2Sound.lean`). Build:
  `lake build check08v2 QEDVerify.Check08v2Sound`.
* Jobs: as `check08` (mixed active sets) plus single-slice jobs searched through the slice kernel;
  more pruning rules (stabilizer majority, isolated-odd bound, affine shortcut, three-qubit
  dictionary). Command line as `check08`.
* One job: `BIN/check08v2 codes/open/code8.json Z 34 run 0 1`
* Full check: `python3 verification/checkers/run_check.py paper code8 --out runs --nproc 16`

### `check11` — lifted products, slices and erasure covers (code11, code12, code13)

* Theorem `QEDVerify.Check11.check11_sound` (`Check11Sound.lean`); sector X from the sector-Z jobs:
  `QEDVerify.Check11.check11_exchange` (`Check11Exch.lean`), which needs `checkExch11` (printed by
  `input` as `"checkExch"`). Build: `lake build check11 QEDVerify.Check11Sound QEDVerify.Check11Exch`.
* Jobs: mixed active sets (as `check08v2`), pure single-slice words, and cover jobs (the top-level
  combinations of an erasure cover, split into ranges); `info` prints the counts. Command line as
  `check08`.
* One job: `BIN/check11 codes/open/code13.json Z 24 run 0 1`
* Full check: `python3 verification/checkers/run_check.py paper code13 --out runs --nproc 16` (also
  code11, code12).
* Even weight: for code11 every qubit lies in 5 or 9 checks of each type, so every logical operator
  has even weight (`QEDVerify.Code11.even_wt_of_odd_degrees`, `Code11.lean`); this lemma is not part
  of `check11_sound` and its hypothesis is not tested by the checker. With it, W = 20 gives d ≥ 22.

### `check21` — affine-flat cover over GF(2¹¹) (code21)

* Theorem `QEDVerify.Check21.check21_sound` (`Check21Sound.lean`), valid for `W ≤ 28`. Build:
  `lake build check21 QEDVerify.Check21Sound`.
* Jobs: job `3·(4·plane + d) + part` for every stored plane, colour `d < 4` and part `0, 1, 2`
  (one, two or three events outside the main rows); `numJobs = 12 · planes`. Command line:
  `check21 FILE X|Z W input|info|run LO HI [STEP]`.
* Even weight: `checkInput` tests that the primary rows partition the qubits, so the all-ones vector
  is a sum of checks and every logical operator has even weight (`QEDVerify.even_wt_of_ones_check`,
  `Cuts.lean`, with `QEDVerify.Code06.isCheck_ones_of_partition`); a separate step, not part of
  `check21_sound`. With it, W = 24 gives d ≥ 26.
* One job: `BIN/check21 codes/open/code21.json Z 24 run 0 1`
* Full check: `python3 verification/checkers/run_check.py paper code21 --out runs --nproc 16`

### `check23` — DPLL search after the reference engine (code23)

* Theorem `QEDVerify.Check23.check23_sound` (`Check23Sound.lean`). Build:
  `lake build check23 QEDVerify.Check23Sound`.
* Jobs: job `j` is the root qubit `j / 16` (the least qubit of the operator) with the first four
  branch decisions given by the bits of `j % 16`; `numJobs = 16 n`. Command line:
  `check23 FILE X|Z W info|input|run LO HI [STEP]`.
* One job: `BIN/check23 codes/open/code23.json Z 19 run 0 1`
* Full check: `python3 verification/checkers/run_check.py paper code23 --out runs --nproc 16`

### `check24` and `check24r` — short polygons on a relabelled file (code24)

* Theorem `QEDVerify.Check24.check24_relabel` (`Check24R.lean`): `checkInput` on the original file
  and on the relabelled file, `relabelOK` on the permutation, and all `check24` jobs on the relabelled
  file give the bound for the original file; even `W`: `check24_relabel_distance`. On a file that
  needs no relabelling, `check24_sound_parts` (`Check24Sound.lean`). Build:
  `lake build check24 check24r QEDVerify.Check24Sound QEDVerify.Check24R`.
* `check24` is `check06` with an oracle that handles rows of weight up to 14; same jobs and command
  line. `check24r ORIGINAL RELABELLED PIFILE` prints `relabelOK` and whether both files have the
  same `n`.
* One job: `BIN/check24 verification/lean/data/code24r.json Z 22 1 run 0 1 1 - 0`; the relabelling:
  `BIN/check24r codes/open/code24.json verification/lean/data/code24r.json verification/lean/data/code24r_pi.txt`
* Full check: `python3 verification/checkers/run_check.py paper code24 --out runs --nproc 16` (runs
  `check24r` and the input test on `codes/open/code24.json` as well).

### `check29` — patch cover (code29, code30)

* Theorem `QEDVerify.Check29.check29_sound` (`Check29Sound.lean`). Build:
  `lake build check29 QEDVerify.Check29Sound`.
* Jobs: job 0 verifies that the blocks of patches cover every set of at most `W/3` patches; job
  `j + 1` takes block `j` in layer 0 against all blocks in layer 1; `numJobs = blocks + 1`.
  Command line: `check29 FILE X|Z W info|input|run LO HI [STEP]`.
* One job: `BIN/check29 codes/open/code30.json Z 23 run 0 1`
* Full check: `python3 verification/checkers/run_check.py paper code30 --out runs --nproc 16`

## Tested for this release

The release copy of `verification/lean` was built (library, every module named on the command line,
all thirteen executables); every `#print axioms` line reported only `propext`, `Classical.choice`,
`Quot.sound`, plus the named `native_decide` axioms of `Cert03.lean` and `Cert04.lean`; no `sorryAx`.
With the scripts in this folder, on the files in `codes/` or on copies with the same `n`, `hx`, `hz`:

* `compare_inputs.py`: all identical; `input_facts.py` on a selection of codes: ALL OK.
* At the paper's cutoffs: code26 (`check06v2`, W = 22, X and Z) and code25 (`check07g`, W = 18, X and
  Z): ACCEPTED, with the conclusions d ≥ 24 and d ≥ 20.
* Known answer: code26 with `check06v2` at W = 24 (code26 has a logical operator of weight 24):
  REJECTED.
* The other paths of the driver at lower cutoffs, complete: phase 2 after a node budget and for
  named jobs (code26, `check06v2`), `--relabel` (code24, `check24` + `check24r`, W = 10), `--exchange`
  (code7, `check07`, W = 10), `check11` with `checkExch` (code13, W = 12): all ACCEPTED.
* Samples (`--sample`) of `check01` (code1), `check08` (code9), `check08v2` (code8), `check21`
  (code21), `check23` (code23, W = 19), `check29` (code30, W = 23): every sampled job true (result
  INCOMPLETE, as for any sample).
