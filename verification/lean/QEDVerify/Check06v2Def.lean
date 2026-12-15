/-
Verified checker for the "short polygon" search, generation 2 (bivariate bicycle codes: code17,
code18, code19, code20, code26, code27, code28): everything the executable `check06v2` runs that
is not already in `Check06Def.lean`.

This module imports only `Check06Def.lean` (no Mathlib).  Its soundness theorem is
`QEDVerify.Check06v2.check06v2_sound` in `Check06v2Sound.lean`.

## What is new

Generation 1 (`Check06Def.lean`, frozen) keeps one root polygon per orbit of ONE cyclic shift (the
fibre shift of length `m`).  The bivariate bicycle codes have a two-dimensional group of
translations: with `q = B·(a·b) + i·b + j` (`B` the block, `i < a`, `j < b`), the translations
`(i, j) ↦ (i + di, j + dj)` map checks to checks and stabilizer rows to stabilizer rows.
Generation 1 only finds the shift of `j` (`m = b`) and therefore grows `a` times as many roots
as necessary.

Generation 2 changes one thing: the test that decides whether an enumerated root polygon is
grown.  `isCanon2` accepts a polygon only if its name is the least among

* the names generation 1 compares it with (`isCanon`: rotations and reflections that start in the
  root's fibre, translated by the fibre shift), and
* its names read from any qubit, in either direction, and translated by `(di, dj)` for every
  `di < a` and the `dj` that moves the starting qubit to column 0, provided the translated name
  is again a name the enumeration produces (`rootedB`: it starts at a qubit of residue 0 whose
  fibre is the least of the polygon).

Everything else is generation 1: the same `checkInput` (and in addition `torusOK`, the test that
the two generating translations and their inverses preserve both row sets and the first half),
the same root enumeration (`frontier`, `dfs`), the same jobs (`numJobs`), the same growth phase
(`rootPart`, `grow`) with the same untrusted oracle (`theOracle`).

The shape `(a, b)` is found by `shapeOf` (not trusted: `checkInput2` tests whatever it returns;
`(1, 1)` is the trivial group and makes generation 2 coincide with generation 1).
-/
import QEDVerify.Check06Def

namespace QEDVerify.Check06v2

open QEDVerify.Check06

/-! ## 1. Torus translations -/

/-- Translation by `(di, dj)` on blocks that are tori of `a` rows and `b` columns: the qubit
`q = B·(a·b) + i·b + j` goes to `B·(a·b) + ((i + di) mod a)·b + (j + dj) mod b`. -/
def trQ (a b di dj q : Nat) : Nat :=
  q / (a * b) * (a * b) + ((q % (a * b) / b + di) % a) * b + (q % (a * b) % b + dj) % b

/-- The two generating translations and their inverses map checks to checks and stabilizer rows
to stabilizer rows, and the block length divides `n` and `n / 2`. -/
def torusOK (f : CodeFile) (sec : Sec) (a b : Nat) : Bool :=
  let C := checks f sec
  let S := stabs f sec
  decide (0 < a) && decide (0 < b) && f.n % (a * b) == 0 && (f.n / 2) % (a * b) == 0 &&
  rowsClosed C (trQ a b 1 0) && rowsClosed C (trQ a b (a - 1) 0) &&
  rowsClosed C (trQ a b 0 1) && rowsClosed C (trQ a b 0 (b - 1)) &&
  rowsClosed S (trQ a b 1 0) && rowsClosed S (trQ a b (a - 1) 0) &&
  rowsClosed S (trQ a b 0 1) && rowsClosed S (trQ a b 0 (b - 1))

/-- Candidate shapes `(a, b)` with `a·b = n / 2`, widest rows first. -/
def shapeCands (n : Nat) : List (Nat × Nat) :=
  let h := n / 2
  ((List.range (h + 1)).reverse.filter (fun b => decide (1 ≤ b) && h % b == 0)).map
    (fun b => (h / b, b))

/-- The shape used (`(1, 1)` = no translation).  Whatever is returned is tested by
`checkInput2`. -/
def shapeOf (f : CodeFile) (sec : Sec) : Nat × Nat :=
  if f.n % 2 == 0 then
    match (shapeCands f.n).find? (fun s => torusOK f sec s.1 s.2) with
    | some s => s
    | none => (1, 1)
  else (1, 1)

/-- Everything the rules assume about the input: the tests of generation 1 and the torus
translations of the shape used. -/
def checkInput2 (f : CodeFile) (sec : Sec) : Bool :=
  checkInput f sec && torusOK f sec (shapeOf f sec).1 (shapeOf f sec).2

/-! ## 2. The canonical name of a root polygon under the torus translations -/

/-- The name of the polygon `L` read from position `i` onwards and translated by `(di, dj)`. -/
def nameTr (a b : Nat) (L : List Nat) (k i di dj : Nat) : List Nat :=
  (List.range k).map (fun j => trQ a b di dj (L.getD ((i + j) % k) 0))

/-- `L` (root first) is a name the root enumeration produces: it starts at a qubit of residue 0
(the root `f·m` of a fibre) and none of its qubits lies in an earlier fibre. -/
def rootedB (m : Nat) (L : List Nat) : Bool :=
  L.getD 0 0 % m == 0 && L.all (fun x => decide (L.getD 0 0 / m ≤ x / m))

/-- The name of `N` read from position `i` and translated by `(di, dj)`, `dj` moving the starting
qubit to column 0, does not beat `key` (or is not a name the enumeration produces). -/
def candOK (cx : Ctx) (a b key : Nat) (N : List Nat) (k i di : Nat) : Bool :=
  let x := N.getD i 0
  let L' := nameTr a b N k i di ((b - x % (a * b) % b) % b)
  !rootedB cx.m L' || decide (key ≤ nameKey cx L')

/-- `L` (root first) has the least key among the names generation 1 compares it with and among
its translated names that the enumeration produces. -/
def isCanon2 (cx : Ctx) (a b : Nat) (L : List Nat) : Bool :=
  let k := L.length
  let key := nameKey cx L
  let R := revName L k
  isCanon cx L &&
  (List.range k).all (fun i => (List.range a).all (fun di =>
    candOK cx a b key L k i di && candOK cx a b key R k i di))

/-! ## 3. Jobs -/

/-- A closed polygon `p` (most recent qubit first, root last): grow it if its name is canonical
for the torus translations.  The verdict does not depend on `u`, which only collects counters. -/
def visit2 {U : Type} (orc : Oracle U) (cx : Ctx) (a b W : Nat) (z0 : St) (u0 : U) (E R r : Nat)
    (p : List Nat) (u : U) : Bool × U :=
  let L := p.reverse
  if isCanon2 cx a b L then
    let res := rootPart orc cx W z0 u0 E R r L
    (res.1, res.2.foldl orc.merge u)
  else (true, u)

def runJob2 {U : Type} (orc : Oracle U) (cx : Ctx) (a b W gmax : Nat) (z0 : St) (u0 : U)
    (E R r : Nat) : Job → U → Bool × U
  | .poly p, u => visit2 orc cx a b W z0 u0 E R r p u
  | .st root path last, u =>
    dfs (visit2 orc cx a b W z0 u0 E R r) cx (distTable cx root) gmax root
      (gmax - 1 - path.length) path last u

/-- Part `r` of `R`, at split depth `E`, of job `j` of the prepared run `P` (the jobs are those
of generation 1), for the shape `(a, b)`; `u0` is the initial oracle state. -/
def runPrepared2 {U : Type} (orc : Oracle U) (P : Prepared) (a b j E R r : Nat) (u0 : U) :
    Bool × U :=
  if !P.ok then (false, u0)
  else
    match P.jobs[j]? with
    | none => (false, u0)
    | some job => runJob2 orc P.cx a b P.W P.gmax P.z0 u0 E R r job u0

/-! ## 4. The functions that are run -/

/-- Part `r` of `R`, at split depth `E`, of job `j` at cutoff `W`, with the oracle giving up
after `B` nodes of one growth run (`B = 0`: never).  The jobs are numbered as in generation 1
(`Check06.numJobs f W D sec` of them). -/
def checkPartB2 (f : CodeFile) (W D : Nat) (sec : Sec) (j E R r B : Nat) : Bool :=
  let P := prep f W D sec
  (runPrepared2 theOracle P (shapeOf f sec).1 (shapeOf f sec).2 j E R r
    { TU.init P.cx W with nodeBudget := B }).1

/-- Job `j` at cutoff `W`: `true` means that no root polygon of the job that is canonical for
the torus translations extends to a logical operator of weight at most `W` (see
`check06v2_sound`). -/
def checkJob2 (f : CodeFile) (W D : Nat) (sec : Sec) (j : Nat) : Bool :=
  checkPartB2 f W D sec j 0 1 0 0

end QEDVerify.Check06v2
