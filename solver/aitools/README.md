# qd — a distance toolbox for CSS codes

`qd` is on your PATH. Every subcommand prints one JSON object on stdout
(progress, if any, goes to stderr). Thread counts default to `$QD_THREADS`.

## Conventions

A code file is JSON `{"n": ..., "hx": [[...], ...], "hz": [[...], ...]}`; each row
lists the zero-based qubits of one stabilizer generator.

* **Sector Z** — Z-type logical operators: supports `z` with `hx·z = 0` that are
  not in the row space of `hz`. Their minimum weight is `d_Z`.
* **Sector X** — the same with `hx` and `hz` exchanged; minimum weight `d_X`.
* `d = min(d_X, d_Z)`.

## Commands

| Command | What it gives you | Guarantee |
|---|---|---|
| `qd info code.json` | n, k, ranks, check weights, Tanner components, whether a sector has only even-weight operators | exact |
| `qd sym code.json -o sym.json` | qubit permutations preserving both check spaces (Tanner-graph automorphisms), their orders, orbit count, and whether an X↔Z *sector exchange* exists (then `d_X = d_Z`) | each permutation is verified |
| `qd ub code.json [--sector X\|Z\|both] [--time S] [--target W]` | a low-weight nontrivial logical found by randomized information-set search | **upper bound only** |
| `qd exact code.json --sector S --cutoff W [--sym sym.json] [--redundant] [--time S] [--optimize]` | exhaustive search through weight `W` | `EXCLUDED` **proves** `d_S ≥ W+1` |
| `qd verify code.json --sector S --support 1,5,9` (or `@file.json`) | is this support a nontrivial logical? | exact |
| `qd quotient code.json --sym sym.json --element 0^16 -o q.json` | the smaller code obtained by folding with a symmetry subgroup | see below |
| `qd pullback q.json --support 3,7` | lifts a quotient support to the original code | see below |
| `qd distance code.json [--ub-time S] [--exact-time S] [--redundant]` | one-shot pipeline: `sym` → `ub` → `exact` with rising cutoffs | reports what it proved |

### `qd exact` statuses

* `EXCLUDED` — the search finished: no nontrivial logical of weight ≤ cutoff
  exists in that sector (`lower_bound = cutoff + 1`).
* `WITNESS` — a nontrivial logical of weight ≤ cutoff was found (`witness`,
  `weight`); the search stopped there, so this is an upper bound. If everything
  below `weight` is already excluded, it is the exact sector distance.
* `OPTIMAL` (with `--optimize`) — the search continued below every witness it
  found; `weight` is the exact sector distance.
* `TIMEOUT` / `WITNESS_TIMEOUT` — **nothing is proven** by an unfinished search.

The effort grows by a roughly constant factor per unit of cutoff (often 2–3×;
check `nodes` and `seconds` of consecutive cutoffs to extrapolate before
launching an expensive run). Passing `--sym` divides the work by the orbit
size. Sectors with only even-weight operators skip odd cutoffs automatically.
If a sector exchange exists, one sector suffices.

`--redundant` adds implied parity checks (each check plus the checks of another
disjoint class through its qubits). The code and all guarantees are unchanged;
only the effort changes. On some codes — typically regular, high-girth ones
whose checks split into classes that each cover every qubit once — it shrinks
the search by one to two orders of magnitude and lowers the growth factor; on
others the heavier rows make it slower. Measure both ways at a small cutoff
(`nodes`, `seconds`) before committing to a long run.

### `qd ub`

Fast when the distance is small or moderate and `n` is up to a few thousand.
`hits` and `distinct_minimum_words` say how often the best weight was found —
many hits on many distinct words make a lighter operator unlikely, but this is
evidence, not proof. For very large `n` (≫ 5000) or large distances its success
probability collapses; use structure instead (quotients, your own search, or
a decoder from the `ldpc` Python package).

### Quotients and pullbacks

If `g` is a symmetry and `K = ⟨g^p⟩`, `qd quotient ... --element 0^p` builds the
code whose qubits are the `K`-orbits. Any undetectable operator of the quotient
pulls back (`qd pullback`) to a `K`-invariant undetectable operator of the
original code whose weight is multiplied by the orbit size. Pullbacks are a
cheap source of *upper bounds* for lifted / quasi-cyclic codes: search the
small quotient, pull back, then `qd verify` nontriviality in the original code.
A quotient says nothing about lower bounds of the original code.

## Typical workflow

```sh
qd info code.json
qd sym code.json -o sym.json
qd ub code.json --time 20                      # upper bounds for both sectors
qd exact code.json --sector Z --cutoff 9 --sym sym.json --time 600
```

or simply `qd distance code.json --ub-time 20 --exact-time 600` and refine by
hand where it could not finish. Think before brute force: product structure,
symmetry, quotients and parity arguments can save hours of search.

## How the tools work (and where the ideas come from)

* `qd exact` is a small DPLL-style constraint solver for parity checks with a
  weight budget: three-valued qubits (free / in / out), unit propagation on
  parity constraints, binary branching on the most constrained violated check,
  a set-packing lower bound, one start per symmetry orbit, and a thread pool
  over sub-trees. These are standard SAT/CSP and exhaustive-search techniques
  (unit propagation, fail-first branching, orbit representatives, hitting-set
  packing bounds, redundant implied constraints); completeness is argued at the
  top of `src/qd_exact.cpp`.
* `qd ub` is information-set decoding (Prange 1962; Leon 1988;
  Canteaut–Chabaud 1998), the method behind the GAP package QDistRnd.
* `qd sym` uses the BLISS graph-automorphism algorithm through `igraph`.
* `qd quotient` is the covering-space fact that invariant chains of a cover
  are pullbacks of chains of the base.

The sources are in `src/` and `qdtools/`; you may read, copy and modify them
in your working directory.
