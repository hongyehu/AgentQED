/-
Sector exchange for the short-polygon checker, generation 2: the test that is run on the file.

For the generalized bicycle and bivariate bicycle codes the block swap with negated coordinates,
`(B, i, j) ↦ (1 − B, −i, −j)`, maps the X checks onto the Z checks and conversely.  `exchangeOK`
tests this on the file; `Check06v2Exch.lean` proves that it transfers an exclusion from the Z
sector to the X sector.  This module imports only `Check06v2Def.lean` (no Mathlib).

The exchange is not needed for a bound that has its own run in each sector; it is an independent
second route (and the only route for a sector whose run has not finished).
-/
import QEDVerify.Check06v2Def

namespace QEDVerify.Check06v2

open QEDVerify.Check06

/-- Block swap with negated torus coordinates: `q = B·(a·b) + i·b + j` goes to
`(1 − B)·(a·b) + ((a − i) mod a)·b + (b − j) mod b`. -/
def exQ (a b q : Nat) : Nat :=
  (1 - q / (a * b)) * (a * b) + ((a - q % (a * b) / b) % a) * b + (b - q % (a * b) % b) % b

/-- Every row of `L`, mapped by `g`, is a row of `L'` (as a set), and every row of `L'` is such an
image. -/
def rowsOnto (L L' : List (List Nat)) (g : Nat → Nat) : Bool :=
  L.all (fun r => L'.any (fun r2 => sameSet r2 (r.map g))) &&
  L'.all (fun r2 => L.any (fun r => sameSet r2 (r.map g)))

/-- `g` maps `{0, …, n − 1}` into itself and is its own inverse there. -/
def involOK (n : Nat) (g : Nat → Nat) : Bool :=
  (List.range n).all (fun q => decide (g q < n) && g (g q) == q)

/-- `g` is an involution of the qubits that maps the rows of `hx` onto the rows of `hz` and the
rows of `hz` onto the rows of `hx`. -/
def exchangeOKg (f : CodeFile) (g : Nat → Nat) : Bool :=
  involOK f.n g && rowsWF f.n f.hx && rowsWF f.n f.hz && rowsOnto f.hx f.hz g && rowsOnto f.hz f.hx g

/-- The exchange test for the shape found by `shapeOf` in the Z sector. -/
def exchangeOK (f : CodeFile) : Bool :=
  exchangeOKg f (exQ (shapeOf f Sec.Z).1 (shapeOf f Sec.Z).2)

end QEDVerify.Check06v2
