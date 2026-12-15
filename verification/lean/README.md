# QEDVerify — the Lean project

Lean 4 (`leanprover/lean4:v4.36.0`, `lean-toolchain`) with Mathlib `v4.36.0` (`lake-manifest.json`).
It contains

* the proofs of the search rules (`QEDVerify/Code*.lean`, `Cuts.lean`, `Minimality.lean`, …),
* the Lean certificates for code3, code4 and code5 (`Cert03.lean`, `Cert04.lean`), which read the
  files in `data/` and prove the distances with no hypothesis left,
* the verified checkers: the programs (`Check*Def.lean` and the modules they import, Lean core and
  `Std` only), their soundness theorems (`Check*Sound.lean`, `Check11Exch.lean`, `Check24R.lean`), and
  thirteen executables (`Check*Main.lean`, targets `check01 … check29` in `lakefile.toml`). How to run
  them is in `../checkers/README.md`.

## Build

With `elan` installed (it fetches the toolchain named in `lean-toolchain`):

```bash
cd verification/lean
lake exe cache get                     # Mathlib's prebuilt files
lake build QEDVerify $(ls QEDVerify/*.lean | sed -e 's|/|.|' -e 's|\.lean$||') \
  check01 check06 check06v2 check07 check07g check08 check08v2 check11 check21 check23 check24 check24r check29 \
  2>&1 | tee build.log
```

The first argument is the library's root module; the `$(ls …)` list names every module, so that the
certificates and all soundness modules are checked as well (the root module imports only the common
part). `LEAN_NUM_THREADS` limits the threads Lean uses. The executables are written to
`.lake/build/bin/`.

## Axioms

The modules end with `#print axioms` lines, whose output is in the build log. The proofs may use only
Lean's three standard axioms; `sorryAx` would mark an unfinished proof:

```bash
grep -c sorryAx build.log                                    # 0
grep -E 'depends on axioms' build.log | grep -oE '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' \
  | sed 's/ //g' | sort -u
```

lists `propext`, `Classical.choice`, `Quot.sound`, and the axioms `…._native.native_decide.ax_…` of
the certificates in `Cert03.lean` and `Cert04.lean`, which evaluate functions on the embedded files
with `native_decide` (so they also trust the Lean compiler, like the checkers' executables). No other
module uses `native_decide`. `QEDVerify/Audit.lean` prints the axioms of the common headline theorems:

```bash
lake env lean QEDVerify/Audit.lean
```

The tutorial `../tutorial/toy_verified_search.lean` (a small verified search, with its soundness proof)
runs in the same environment:

```bash
lake env lean ../tutorial/toy_verified_search.lean
```

## The files in `data/`

`data/` holds input files with the fields `schema`, `name`, `n`, `hx` and `hz`. Lean reads `n`, `hx` and `hz`,
and `Cert04.lean` also reads `name`. Run `python3 ../checkers/compare_inputs.py` from `verification/lean/`
to compare the qubit counts and check matrices with the solver's inputs in `codes/`.

`code3_answer.json`, `code4_answer.json` and `code5_answer.json` contain the certified answers (method and
witness). `code24r.json` and `code24r_pi.txt` contain the relabelled copy of code24 and its permutation
(see [`../checkers/README.md`](../checkers/README.md)).

Job lines of the checkers carry a field `"host"`, taken from an environment variable (`QED_HOST`,
`CHECK08_HOST`, …) with a fixed default; it is informational only.
