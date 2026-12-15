/-
Relabelling test for `check24` (code24): everything the executable `check24r` runs.

`check24` (= the trusted part of `check06`) uses one symmetry, the fibre shift
`q ↦ m·⌊q/m⌋ + (q + 1) mod m`, found by `findShift` and tested by `checkInput`.  The symmetry of
code24 (the affine map `σ : t ↦ 673 t + 48` on the 768 times of each of the 12 blocks, orbits
of length 16) is not of that form in the labels of the file, so on `code24.json` `findShift`
returns `1` and every root polygon is grown 16 times (once per translate).

The relabelled file `f'` (`verification/lean/data/code24r.json`) is an untrusted input.
It has the same number of qubits as `f`. Its rows are the rows of `f` under a permutation
chosen so that `σ` becomes the fibre shift of
length 16.  `check24` is run on `f'`.  `relabelOK f hx' hz' pi` tests that `x ↦ pi[x]` is a
permutation of `{0, …, n−1}` carrying the rows of `hx'` onto the rows of `f.hx` and the rows of
`hz'` onto the rows of `f.hz` (each row of either list is the image of a row of the other); the
theorem `check24_relabel` (`Check24R.lean`) then moves the bound from `f'` to `f`.

Lean core only (imports `Check06Def`).
-/
import QEDVerify.Check06Def

namespace QEDVerify.Check24

open QEDVerify.Check06

/-- Every row of `A`, mapped by `g`, is (as a set) a row of `B`.  (The image of `r` is computed
once per row of `A`: `g` reads a list and is not cheap.) -/
def rowsInto (A B : List (List Nat)) (g : Nat → Nat) : Bool :=
  A.all (fun r => let rg := r.map g; B.any (fun r2 => sameSet r2 rg))

/-- The list `l` with `l[pi[x]] = x` for `x < n` (the inverse, if `pi` is a permutation; whatever
is returned is tested by `relabelOK`). -/
def invList (n : Nat) (pi : List Nat) : List Nat :=
  ((List.range n).foldl (fun (a : Array Nat) x => a.setIfInBounds (pi.getD x 0) x)
    (Array.replicate n 0)).toList

/-- `pi` (new label `x` ↦ old label `pi[x]`) is a permutation of `{0, …, n−1}`, and it and its
inverse map the rows of `hx'` onto rows of `f.hx` and back, and the rows of `hz'` onto rows of
`f.hz` and back. -/
def relabelOK (f : CodeFile) (hx' hz' : List (List Nat)) (pi : List Nat) : Bool :=
  let pinv := invList f.n pi
  let g : Nat → Nat := fun x => pi.getD x 0
  let h : Nat → Nat := fun y => pinv.getD y 0
  pi.length == f.n && pi.all (fun y => decide (y < f.n)) &&
  pinv.length == f.n && pinv.all (fun x => decide (x < f.n)) &&
  (List.range f.n).all (fun x => h (g x) == x && g (h x) == x) &&
  rowsInto hx' f.hx g && rowsInto f.hx hx' h &&
  rowsInto hz' f.hz g && rowsInto f.hz hz' h

end QEDVerify.Check24
