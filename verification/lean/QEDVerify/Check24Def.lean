/-
Verified checker `check24`: the short-polygon checker of `Check06Def.lean` (generation 1),
unchanged in everything that is trusted, with the untrusted oracle allowed to handle rows of
weight up to 14.

Why: `TU.init` (the initial state of the oracle `theOracle` of `Check06Def.lean`) switches its
tables off for rows of weight above 10 (`w := 0`, `ws := 0`).  On a file with weight-12 rows
(code24, Kasai affine-permutation code) `checkInput` is true, but the oracle then finds no
available qubit on any row and indexes its majority table out of bounds: the search is sound
but has no pruning at all.  The oracle's encodings use positions `0 … 14` of a row
(`16·row + position`, position 15 is the "whole row" marker of `cleanP`), so rows of weight
`≤ 14` fit.  `initW` is `TU.init` with the limit 10 replaced by 14; nothing else differs.

The trusted part — `checkInput`, the root enumeration (`prep`, `frontier`, `dfs`, `isCanon`),
the growth phase `grow` with its verified witnesses and cuts, `runPrepared` — is that of
`Check06Def.lean`, imported, not copied.  The soundness theorem `check24_sound`
(`Check24Sound.lean`) is the theorem of `Check06Sound.lean` for this initial oracle state; the
growth lemma `Check06.rootPart_sound` is proved for every oracle and every initial state.

This module imports `Check06Def` only (Lean core, no Mathlib).
-/
import QEDVerify.Check06Def

namespace QEDVerify.Check24

open QEDVerify.Check06

/-- Largest row weight for which the oracle builds its tables. -/
def wideLimit : Nat := 14

/-- The initial oracle state: `TU.init` with its tables built for rows of weight `≤ 14`
(majority table of the stabilizer rows, row weight used by `bound`). -/
def initW (cx : Ctx) (W : Nat) : TU := Id.run do
  let t := TU.init cx W
  let w := (cx.row 0).length
  let ws := (cx.stabRow 0).length
  let wsr := if ws ≤ wideLimit then ws else 0
  let mut rule : Array Nat := Array.replicate ((wsr + 1) <<< wsr) 0
  for h in [0:wsr + 1] do
    for mask in [0:1 <<< wsr] do
      rule := rule.set! ((h <<< wsr) + mask) (ruleEntry wsr h mask)
  return { t with w := if w ≤ wideLimit then w else 0, ws := wsr, rule := rule,
                  rbase := t.stabHalf.map (fun h => h <<< wsr) }

/-! ## The functions that are run -/

/-- Part `r` of `R`, at split depth `E`, of job `j` at cutoff `W`, with the oracle giving up
after `B` nodes of one growth run (`B = 0`: never). -/
def checkPartBW (f : CodeFile) (W D : Nat) (sec : Sec) (j E R r B : Nat) : Bool :=
  let P := prep f W D sec
  (runPrepared theOracle P j E R r { initW P.cx W with nodeBudget := B }).1

/-- Job `j` at cutoff `W` as a whole. -/
def checkJobW (f : CodeFile) (W D : Nat) (sec : Sec) (j : Nat) : Bool :=
  checkPartBW f W D sec j 0 1 0 0

end QEDVerify.Check24
