/-
Verified checker `check07g`: the short-polygon checker `check07` (`Check07Def.lean`), with one
change in the input test.  Written for code25 (Panteleev–Kalachev A1, every qubit on 5 checks).

`check07`'s `checkInput` requires a covering class (the first `rows.size / deg` checks contain
every qubit exactly once).  It is used for one thing only: the all-ones vector is then a sum of
checks, so every undetectable support has even weight (`check07_even`).  code25 has no covering
class (127 checks of weight 10 cannot hold each of 254 qubits once), but its column degree 5 is
odd, which gives the same conclusion: the sum of all checks is the all-ones vector
(`Code06.isCheck_ones_of_odd_cover`).  `checkInputG` accepts either:

    checkInputG f sec = checkInput f sec, with `coverOK cx` replaced by `coverOK cx || oddDegOK cx`.

Everything else the executable runs (`prep`, `numJobs`, `runPrepared`, `checkPartB`, `checkJob`,
the oracle `theOracle`) is `Check07Def.lean`, imported, not copied; a ledger line of `check07g`
is a value of `Check07.checkPartB`, exactly as for `check07`.  The proof files
`Check07G{Base,Input,Shift,Enum,Grow,Sound}.lean` are copies of `Check07{…}.lean` in the namespace
`QEDVerify.Check07.G` (so that the names of `Check07Def.lean` resolve as in the originals).
The only changes besides the names are the field `evenSrc`
of `InputOK` (in place of `cover`), its proof in `inputOK_of_checkInputG`, and `check07g_even`.
`check07` and its proof files are left as they are, because the code7 evidence refers to them.

This module imports `Check07Def` only (Lean core, no Mathlib).
-/
import QEDVerify.Check07Def

namespace QEDVerify.Check07.G

/-- The column degree is odd (then the sum of all checks is the all-ones vector). -/
def oddDegOK (cx : Ctx) : Bool := cx.deg % 2 == 1

/-- Everything the rules assume about the input: `Check07.checkInput` with the covering class
replaced by "covering class or odd column degree". -/
def checkInputG (f : CodeFile) (sec : Sec) : Bool :=
  let cx := mkCtx f sec
  let C := checks f sec
  let S := stabs f sec
  decide (0 < cx.m) && f.n % cx.m == 0 && (f.n / 2) % cx.m == 0 &&
  rowsWF f.n C && rowsWF f.n S && C.all (fun r => decide (2 ≤ r.length)) &&
  decide (3 ≤ cx.deg) && colOK cx && (coverOK cx || oddDegOK cx) && squareFreeOK cx && commOK cx &&
  rowsClosed C (shiftQ cx.m) && rowsClosed C (unshiftQ cx.m) &&
  rowsClosed S (shiftQ cx.m) && rowsClosed S (unshiftQ cx.m)

end QEDVerify.Check07.G
