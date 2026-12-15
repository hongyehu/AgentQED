/-
Verified checker for the "short polygon" search (code6, code10): everything the executable runs.

This module imports neither Mathlib nor the rest of `QEDVerify`.  Its soundness theorem is
`QEDVerify.Check06.check06_sound` in `Check06Sound.lean`.

## How the checker is organised

*Trusted part* (sections 1–6; every function here is covered by the soundness proof):

* `checkInput` tests on the file what the rules assume: entries in range, rows without repeated
  qubits, the table `col` of the three checks through each qubit, no two qubits on two common
  checks, commutation of checks and stabilizer rows, and that the fibre shift of length `m`
  preserves both row sets and the first half of the qubits.
* The roots are the chordless polygons with at most `gmaxOf W` qubits, enumerated by `dfs` from the
  qubits `f·m` (one per fibre); a polygon is handed to the growth phase only if its name is the
  least among its translated and reflected names (`isCanon`).
* `grow` extends a partial support `s` (state array `stt`: 0 free, 1 selected, 2 excluded).  At
  each node it asks the *oracle* for a `Plan` and verifies what the plan claims before using it:
    - `kind = 0`: `s` is closed and a sum of stabilizer rows (`closedOK`, the rows are listed);
    - `kind = 1`: `s` already meets a stabilizer row in more than the majority rule allows;
    - `kind = 2`: more than `3·left` odd checks (listed, verified one by one);
    - otherwise: a list of qubits that cannot be added, each with a witness (`Wit`: stabilizer
      majority, a shorter polygon, a third hit on a row), then an odd check `pivot`, and a list
      of cuts (lists of checks) verified by `pack` to be odd on `s` and pairwise disjoint on the
      free qubits.  If there are more cuts than qubits left the node is closed, otherwise the
      search branches on the free qubits of the pivot (those listed in `plan.list` first, which
      only changes the order), excluding each tried qubit for the later siblings (`loopC`).

*Untrusted part* (section 7): the oracle `theOracle`, a port of the solver's data structures
(`cycles.cpp`, `search.cpp`: the incremental stabilizer tables, the `members`/`adj` masks, `bound`
with `allocate` and `clean`).  It only proposes plans.  The soundness theorem is proved for every
oracle, so nothing in section 7 has to be believed.

A job is one state of the root enumeration after `D` expansion steps (`frontier`), or one polygon
that closes before that depth.  A job with a very large growth tree can be run in parts
(`checkPart`): the top `E` levels of the growth from each root are searched in every part, and the
nodes left open at that depth are distributed by their number modulo `R`.
-/

namespace QEDVerify.Check06

/-! ## 1. Input -/

/-- The content of a code file: number of qubits and the two lists of rows. -/
structure CodeFile where
  n : Nat
  hx : List (List Nat)
  hz : List (List Nat)

/-- The sector searched: `Z` = Z-type logical operators (syndrome rows `hx`, stabilizers `hz`),
`X` = X-type logical operators (syndrome rows `hz`, stabilizers `hx`). -/
inductive Sec where
  | X
  | Z
  deriving DecidableEq, Repr, Inhabited

/-- Syndrome rows of the sector. -/
def checks (f : CodeFile) : Sec → List (List Nat)
  | .Z => f.hx
  | .X => f.hz

/-- Stabilizer generators of the sector. -/
def stabs (f : CodeFile) : Sec → List (List Nat)
  | .Z => f.hz
  | .X => f.hx

/-- Static tables of one sector. -/
structure Ctx where
  n : Nat
  m : Nat
  half : Nat
  rows : Array (List Nat)
  col : Array (List Nat)
  stab : Array (List Nat)
  budget : Bool
  deriving Inhabited

@[inline] def Ctx.row (cx : Ctx) (c : Nat) : List Nat := cx.rows.getD c []
@[inline] def Ctx.colOf (cx : Ctx) (q : Nat) : List Nat := cx.col.getD q []
@[inline] def Ctx.stabRow (cx : Ctx) (i : Nat) : List Nat := cx.stab.getD i []

/-- `q` lies on check `c`, read from the column table. -/
@[inline] def memRow (cx : Ctx) (c q : Nat) : Bool := (cx.colOf q).contains c

/-- The checks through each qubit, in increasing order (verified by `colOK`). -/
def mkCol (n : Nat) (rows : List (List Nat)) : Array (List Nat) := Id.run do
  let mut col : Array (List Nat) := Array.replicate n []
  let mut c := 0
  for r in rows do
    for q in r do
      col := col.modify q (fun l => l ++ [c])
    c := c + 1
  return col

/-- The fibre shift: residue inside the fibre advanced by one. -/
def shiftQ (m q : Nat) : Nat := q / m * m + (q + 1) % m

/-- Its inverse. -/
def unshiftQ (m q : Nat) : Nat := q / m * m + (q + (m - 1)) % m

def sameSet (l1 l2 : List Nat) : Bool :=
  l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)

/-- Every row, mapped by `g`, is again a row (as a set). -/
def rowsClosed (rows : List (List Nat)) (g : Nat → Nat) : Bool :=
  rows.all (fun r => rows.any (fun r2 => sameSet r2 (r.map g)))

/-- Candidate fibre lengths, in the order of the solver's `prep_cert.py` / `prepare.py`. -/
def shiftCands (n : Nat) : List Nat :=
  (if n % 10 == 0 then [n / 10] else []) ++
  (if n % 2 == 0 then
    ((List.range (n / 2 + 1)).reverse.filter (fun m => decide (2 ≤ m) && (n / 2) % m == 0))
   else [])

/-- The fibre length used (1 = no symmetry).  Whatever is returned is tested by `checkInput`. -/
def findShift (n : Nat) (C S : List (List Nat)) : Nat :=
  match (shiftCands n).find?
      (fun m => decide (1 < m) && rowsClosed C (shiftQ m) && rowsClosed S (shiftQ m)) with
  | some m => m
  | none => 1

def mkCtx (f : CodeFile) (sec : Sec) : Ctx :=
  let C := checks f sec
  let S := stabs f sec
  { n := f.n, m := findShift f.n C S, half := f.n / 2, rows := C.toArray, col := mkCol f.n C,
    stab := S.toArray, budget := (C.headD []).length != 6 }

def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- Entries below `n`, no repeated entry. -/
def rowsWF (n : Nat) (rows : List (List Nat)) : Bool :=
  rows.all (fun r => r.all (fun q => decide (q < n)) && nodupB r)

/-- The column table lists, for every qubit, exactly the checks through it, and there are three. -/
def colOK (cx : Ctx) : Bool :=
  cx.col.size == cx.n &&
  (List.range cx.n).all (fun q =>
    let l := cx.colOf q
    l.length == 3 && nodupB l &&
      l.all (fun c => decide (c < cx.rows.size) && (cx.row c).contains q)) &&
  (List.range cx.rows.size).all (fun c => (cx.row c).all (fun q => (cx.colOf q).contains c))

/-- No two qubits lie on two common checks: the other qubits of the checks through `q` are
pairwise different. -/
def squareFreeOK (cx : Ctx) : Bool :=
  (List.range cx.n).all (fun q =>
    nodupB ((cx.colOf q).flatMap (fun c => (cx.row c).filter (fun x => x != q))))

/-- Every stabilizer row meets every check in an even number of qubits. -/
def commOK (cx : Ctx) : Bool :=
  (List.range cx.stab.size).all (fun i =>
    (List.range cx.rows.size).all (fun c =>
      ((cx.stabRow i).countP (fun x => memRow cx c x)) % 2 == 0))

/-- Everything the rules assume about the input. -/
def checkInput (f : CodeFile) (sec : Sec) : Bool :=
  let cx := mkCtx f sec
  let C := checks f sec
  let S := stabs f sec
  decide (0 < cx.m) && f.n % cx.m == 0 && (f.n / 2) % cx.m == 0 &&
  rowsWF f.n C && rowsWF f.n S && C.all (fun r => decide (2 ≤ r.length)) &&
  colOK cx && squareFreeOK cx && commOK cx &&
  rowsClosed C (shiftQ cx.m) && rowsClosed C (unshiftQ cx.m) &&
  rowsClosed S (shiftQ cx.m) && rowsClosed S (unshiftQ cx.m)

/-! ## 2. State arrays -/

/-- One byte per qubit. -/
abbrev St := ByteArray

@[inline] def rd (a : St) (i : Nat) : UInt8 := a.get! i
@[inline] def wr (a : St) (i : Nat) (v : UInt8) : St := a.set! i v

def zeros (n : Nat) : St := ⟨Array.replicate n 0⟩

/-- Number of selected qubits (state 1) among the entries of `r`. -/
def cnt1 (stt : St) (r : List Nat) : Nat := r.countP (fun x => rd stt x == 1)

/-- Check `c` meets the selected set in an odd number of qubits. -/
def rowOdd (cx : Ctx) (stt : St) (c : Nat) : Bool := cnt1 stt (cx.row c) % 2 == 1

/-! ## 3. Witnesses that a free qubit cannot be added -/

/-- Why a qubit `q` cannot belong to the operator that is followed. -/
inductive Wit where
  /-- with `q`, stabilizer row `i` would be met in more than half (or in half, with more than
  half of its first-half qubits) -/
  | maj (i : Nat)
  /-- `q` lies on the checks `a ≠ b`; `path` is a path of selected qubits from a qubit of `a` to a
  qubit of `b`, short enough to close a polygon smaller than the root -/
  | cyc (a b : Nat) (path : List Nat)
  /-- check `c` through `q` already has two selected qubits -/
  | third (c : Nat)
  deriving Inhabited

def majForbid (cx : Ctx) (stt : St) (i q : Nat) : Bool :=
  let r := cx.stabRow i
  let k := cnt1 stt r + 1
  let h := r.countP (fun x => rd stt x == 1 && decide (x < cx.half)) + (if q < cx.half then 1 else 0)
  let w := r.length
  let hw := r.countP (fun x => decide (x < cx.half))
  r.contains q && (decide (w < 2 * k) || (2 * k == w && decide (hw < 2 * h)))

/-- The selected set itself violates the majority rule on stabilizer row `i`. -/
def majViol (cx : Ctx) (stt : St) (i : Nat) : Bool :=
  let r := cx.stabRow i
  let k := cnt1 stt r
  let h := r.countP (fun x => rd stt x == 1 && decide (x < cx.half))
  let w := r.length
  let hw := r.countP (fun x => decide (x < cx.half))
  decide (w < 2 * k) || (2 * k == w && decide (hw < 2 * h))

/-- Two different qubits on a common check. -/
def adjQ (cx : Ctx) (x y : Nat) : Bool := x != y && (cx.colOf x).any (fun c => memRow cx c y)

/-- All entries selected, consecutive entries adjacent. -/
def chainOK (cx : Ctx) (stt : St) : List Nat → Bool
  | [] => true
  | [x] => rd stt x == 1
  | x :: y :: l => rd stt x == 1 && adjQ cx x y && chainOK cx stt (y :: l)

def cycForbid (cx : Ctx) (g : Nat) (stt : St) (q a b : Nat) (path : List Nat) : Bool :=
  a != b && memRow cx a q && memRow cx b q &&
  (match path.head?, path.getLast? with
   | some x, some y => memRow cx a x && memRow cx b y
   | _, _ => false) &&
  chainOK cx stt path && decide (path.length + 2 ≤ g)

/-- The cases in which a support of weight at most `W` without polygon smaller than `g` meets every
check in at most two qubits. -/
def thirdOn (g W : Nat) : Bool :=
  (decide (6 ≤ g) && decide (W < 28)) || (decide (7 ≤ g) && decide (W < 39)) ||
    (decide (8 ≤ g) && decide (W < 60))

def thirdForbid (cx : Ctx) (g W : Nat) (stt : St) (q c : Nat) : Bool :=
  thirdOn g W && memRow cx c q && decide (2 ≤ cnt1 stt (cx.row c))

def witOK (cx : Ctx) (g W : Nat) (stt : St) (q : Nat) : Wit → Bool
  | .maj i => majForbid cx stt i q
  | .cyc a b path => cycForbid cx g stt q a b path
  | .third c => thirdForbid cx g W stt q c

/-- Verify the witnesses one by one and mark the qubits as excluded (state 2). -/
def markAll (cx : Ctx) (g W : Nat) : St → List (Nat × Wit) → Option St
  | stt, [] => some stt
  | stt, (q, w) :: rest =>
    if decide (q < cx.n) && rd stt q == 0 && witOK cx g W stt q w then
      markAll cx g W (wr stt q 2) rest
    else none

/-! ## 4. Cuts -/

/-- Parity toggle on the free states: 0 ↔ 4 (free, not charged), 3 ↔ 5 (free, charged). -/
def tog (v : UInt8) : UInt8 :=
  if v == 0 then 4 else if v == 4 then 0 else if v == 3 then 5 else if v == 5 then 3 else v

def togList (C : St) (r : List Nat) : St := r.foldl (fun C x => wr C x (tog (rd C x))) C

/-- Charge a free qubit (state 3). -/
def chg (v : UInt8) : UInt8 := if v == 0 || v == 4 || v == 5 then 3 else v

def chgList (C : St) (r : List Nat) : St := r.foldl (fun C x => wr C x (chg (rd C x))) C

/-- One cut, given as a list of checks: their sum must be odd on the selected set and must vanish
on the free qubits charged by earlier cuts; then every free qubit of these checks is charged. -/
def cutStep (cx : Ctx) (C : St) (cut : List Nat) : Option St :=
  let par := cut.foldl (fun a c => a + cnt1 C (cx.row c)) 0
  let C1 := cut.foldl (fun C c => togList C (cx.row c)) C
  if par % 2 == 1 &&
      cut.all (fun c => decide (c < cx.rows.size) && (cx.row c).all (fun x => rd C1 x != 5)) then
    some (cut.foldl (fun C c => chgList C (cx.row c)) C1)
  else none

/-- Verify the cuts in order; returns their number and the array with the charged qubits. -/
def pack (cx : Ctx) : St → Nat → List (List Nat) → Option (Nat × St)
  | C, t, [] => some (t, C)
  | C, t, cut :: rest =>
    match cutStep cx C cut with
    | none => none
    | some C' => pack cx C' (t + 1) rest

/-- Child-budget rule: with `t` packed cuts (charged qubits in `C`), adding `x` leaves
`t - [x charged]` cuts and creates one new disjoint odd check for every even check through `x`
without other charged qubit; if that exceeds `left - 1` the child is impossible. -/
def budgetCut (cx : Ctx) (stt C : St) (t left x : Nat) : Bool :=
  let J := (cx.colOf x).countP
    (fun c => !rowOdd cx stt c && (cx.row c).all (fun z => rd C z != 3 || z == x))
  let ch := if rd C x == 3 then 1 else 0
  decide (left ≤ (t - ch) + J)

/-- The selected set is the sum of the stabilizer rows listed in `combo`. -/
def spanOK (cx : Ctx) (stt z0 : St) (combo : List Nat) : Bool :=
  let T := combo.foldl (fun T i => togList T (cx.stabRow i)) z0
  combo.all (fun i => decide (i < cx.stab.size)) &&
    (List.range cx.n).all (fun x => (rd T x == 4) == (rd stt x == 1))

/-- The selected set is nonempty, closed (every check even) and a sum of stabilizer rows. -/
def closedOK (cx : Ctx) (s : List Nat) (stt z0 : St) (combo : List Nat) : Bool :=
  !s.isEmpty && s.all (fun x => (cx.colOf x).all (fun c => !rowOdd cx stt c)) &&
    spanOK cx stt z0 combo

def strictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a < b) && strictInc (b :: l)

/-- More than `3·left` different odd checks. -/
def oddCount (cx : Ctx) (stt : St) (left : Nat) (odds : List Nat) : Bool :=
  strictInc odds && odds.all (fun c => decide (c < cx.rows.size) && rowOdd cx stt c) &&
    decide (3 * left < odds.length)

/-! ## 5. Growth -/

/-- What the oracle proposes at a node.  Nothing in it is trusted. -/
structure Plan where
  kind : Nat := 3
  aux : Nat := 0
  list : List Nat := []
  unav : List (Nat × Wit) := []
  cuts : List (List Nat) := []
  pivot : Nat := 0
  deriving Inhabited

/-- The oracle: a state of any type `U`, a function proposing a plan, and notifications.
`merge` is only used to add up counters. -/
structure Oracle (U : Type) where
  plan : U → St → Nat → Plan × U
  push : U → Nat → U
  pop : U → U
  load : U → List Nat → U
  merge : U → U → U

/-- An open node of the growth phase: budget, partial support (most recent qubit first) and
state array. -/
structure Sub where
  left : Nat
  s : List Nat
  stt : St
  deriving Inhabited

/-- Branch over the candidates in order: the candidate is selected (state 1) in the child, and
excluded (state 2) for the later siblings.  The open nodes left by the children are collected. -/
def loopC {U : Type} (child : Nat → St → U → Bool × U × List Sub) :
    List Nat → St → U → Bool × U × List Sub
  | [], _, u => (true, u, [])
  | x :: rest, stt, u =>
    let r := child x (wr stt x 1) u
    if r.1 then
      let r2 := loopC child rest (wr stt x 2) r.2.1
      (r2.1, r2.2.1, r.2.2 ++ r2.2.2)
    else (false, r.2.1, [])

/-- The growth phase from the partial support `s` (state `stt`) with `left` qubits to spend.
With `E = some e` the search stops `e` levels below and returns the nodes reached there as open
nodes; with `E = none` it is complete.  `true` means: no operator of the kind followed extends
`s` within the budget, unless it extends one of the open nodes returned. -/
def grow {U : Type} (orc : Oracle U) (cx : Ctx) (g W : Nat) (z0 : St) :
    Option Nat → Nat → List Nat → St → U → Bool × U × List Sub
  | E, left, s, stt, u =>
    if E == some 0 then (true, u, [{ left := left, s := s, stt := stt }])
    else
      let pu := orc.plan u stt left
      let plan := pu.1
      let u := pu.2
      if plan.kind == 0 then (closedOK cx s stt z0 plan.list, u, [])
      else if plan.kind == 1 then (majViol cx stt plan.aux, u, [])
      else if plan.kind == 2 then (oddCount cx stt left plan.list, u, [])
      else if plan.kind == 4 then (false, u, [])
      else
        match markAll cx g W stt plan.unav with
        | none => (false, u, [])
        | some stt1 =>
          if !(decide (plan.pivot < cx.rows.size) && rowOdd cx stt1 plan.pivot) then (false, u, [])
          else
            match left with
            | 0 => (true, u, [])
            | left' + 1 =>
              match pack cx stt1 0 plan.cuts with
              | none => (false, u, [])
              | some (t, C) =>
                if left' + 1 < t then (true, u, [])
                else
                  let row := cx.row plan.pivot
                  let ordered := plan.list.filter (fun x => row.contains x) ++
                    row.filter (fun x => !plan.list.contains x)
                  let cands := ordered.filter (fun x =>
                    rd stt1 x == 0 && !(cx.budget && budgetCut cx stt1 C t (left' + 1) x))
                  loopC (fun x stt' u =>
                    let r := grow orc cx g W z0 (E.map (fun e => e - 1)) left' (x :: s) stt'
                      (orc.push u x)
                    (r.1, orc.pop r.2.1, r.2.2)) cands stt1 u

/-- The complete growth phase from the open nodes number `i, i + 1, …` of `root` whose number is
`r` modulo `R`.  Each one starts from the initial oracle state `u0`, so that what is computed
for one open node does not depend on the others.  The final oracle states are returned for
their counters. -/
def subsRun {U : Type} (orc : Oracle U) (cx : Ctx) (W : Nat) (z0 : St) (u0 : U) (root : List Nat)
    (R r : Nat) : Nat → List Sub → List U → Bool × List U
  | _, [], acc => (true, acc)
  | i, sub :: rest, acc =>
    if i % R == r then
      let added := (sub.s.take (sub.s.length - root.length)).reverse
      let res := grow orc cx root.length W z0 none sub.left sub.s sub.stt
        (added.foldl orc.push (orc.load u0 root))
      if res.1 then subsRun orc cx W z0 u0 root R r (i + 1) rest (res.2.1 :: acc)
      else (false, res.2.1 :: acc)
    else subsRun orc cx W z0 u0 root R r (i + 1) rest acc

/-- The growth phase from a root polygon (list of its qubits), part `r` of `R` at split depth
`E`: the top `E` levels are searched, and of the open nodes left at that depth those with number
`r` modulo `R` are searched completely.  `E = 0`, `R = 1`, `r = 0` is the whole search. -/
def rootPart {U : Type} (orc : Oracle U) (cx : Ctx) (W : Nat) (z0 : St) (u0 : U) (E R r : Nat)
    (root : List Nat) : Bool × List U :=
  let stt := root.foldl (fun a x => wr a x 1) z0
  if E == 0 then
    subsRun orc cx W z0 u0 root R r 0 [{ left := W - root.length, s := root, stt := stt }] []
  else
    let top := grow orc cx root.length W z0 (some E) (W - root.length) root stt (orc.load u0 root)
    if top.1 then subsRun orc cx W z0 u0 root R r 0 top.2.2 [top.2.1]
    else (false, [top.2.1])

/-! ## 6. Root enumeration and jobs -/

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: insertNat x l

def sortNat (l : List Nat) : List Nat := l.foldr insertNat []

/-- A list of qubit numbers read as a number in base `n`. -/
def keyOf (n : Nat) (l : List Nat) : Nat := l.foldl (fun a x => a * n + x) 0

/-- The key by which the names of a polygon are compared (any function would be sound). -/
def nameKey (cx : Ctx) (L : List Nat) : Nat :=
  if cx.budget then keyOf cx.n L else keyOf cx.n (sortNat L ++ L)

/-- The name of the polygon `L` read from position `i` onwards, translated so that `L[i]` gets
residue 0. -/
def nameAt (m : Nat) (L : List Nat) (k i : Nat) : List Nat :=
  let t := (L.getD i 0) % m
  (List.range k).map (fun j =>
    let x := L.getD ((i + j) % k) 0
    x / m * m + (x + (m - t)) % m)

/-- The polygon read in the other direction from the same qubit. -/
def revName (L : List Nat) (k : Nat) : List Nat :=
  (List.range k).map (fun j => L.getD ((k - j) % k) 0)

/-- `L` (root first) has the least key among the names of its polygon that start at a qubit of
the root's fibre translated to residue 0. -/
def isCanon (cx : Ctx) (L : List Nat) : Bool :=
  let k := L.length
  let key := nameKey cx L
  let R := revName L k
  (List.range k).all (fun i =>
    (L.getD i 0 / cx.m != L.getD 0 0 / cx.m || decide (key ≤ nameKey cx (nameAt cx.m L k i))) &&
    (R.getD i 0 / cx.m != L.getD 0 0 / cx.m || decide (key ≤ nameKey cx (nameAt cx.m R k i))))

/-- A closed polygon `p` (most recent qubit first, root last): grow it if its name is canonical.
The verdict does not depend on `u`, which only collects the counters. -/
def visit {U : Type} (orc : Oracle U) (cx : Ctx) (W : Nat) (z0 : St) (u0 : U) (E R r : Nat)
    (p : List Nat) (u : U) : Bool × U :=
  let L := p.reverse
  if isCanon cx L then
    let res := rootPart orc cx W z0 u0 E R r L
    (res.1, res.2.foldl orc.merge u)
  else (true, u)

/-- Sequential conjunction threading the oracle state. -/
def allM {α U : Type} (f : α → U → Bool × U) : List α → U → Bool × U
  | [], u => (true, u)
  | a :: l, u =>
    let r := f a u
    if r.1 then allM f l r.2 else (false, r.2)

/-- `d` is a lower bound for the distance to `root` in the qubit graph: it is 0 at the root and
changes by at most one along an edge. -/
def distOK (cx : Ctx) (root : Nat) (d : Array Nat) : Bool :=
  d.getD root 1 == 0 &&
  (List.range cx.n).all (fun x => (cx.colOf x).all (fun c =>
    (cx.row c).all (fun y => decide (d.getD x 0 ≤ d.getD y 0 + 1))))

/-- Breadth-first distances from `root` (not trusted: `distTable` verifies them with `distOK`). -/
def bfs (cx : Ctx) (root : Nat) : Array Nat := Id.run do
  let mut d : Array Nat := Array.replicate cx.n 999
  if root < cx.n then
    d := d.set! root 0
    let mut queue : Array Nat := #[root]
    let mut i := 0
    for _ in [0:cx.n] do
      if i < queue.size then
        let v := queue[i]!
        i := i + 1
        let dv := d[v]!
        for c in cx.colOf v do
          for y in cx.row c do
            if d.getD y 0 == 999 then
              d := d.set! y (dv + 1)
              queue := queue.push y
  return d

def distTable (cx : Ctx) (root : Nat) : Array Nat :=
  let d := bfs cx root
  if distOK cx root d then d else Array.replicate cx.n 0

/-- What happens when `x`, on check `c` with the last qubit of `path`, is appended:
0 = rejected, 1 = the path is extended, 2 = the polygon closes. -/
def stepKind (cx : Ctx) (d : Array Nat) (gmax root : Nat) (path : List Nat) (c x : Nat) : Nat :=
  if x == root || path.contains x || decide (x / cx.m < root / cx.m) ||
      decide (gmax < path.length + 1 + (d.getD x 0 - 1)) then 0
  else
    match (cx.colOf x).filter (fun a => a != c && path.any (fun y => memRow cx a y)) with
    | [] => 1
    | [a] =>
      if memRow cx a root && path.all (fun y => !memRow cx a y || y == root) &&
          decide (2 ≤ path.length) then 2 else 0
    | _ => 0

/-- The checks through the last qubit of the path other than the one just used. -/
def nextChecks (cx : Ctx) (tail : Nat) (last : Option Nat) : List Nat :=
  (cx.colOf tail).filter (fun c => some c != last)

/-- Depth-first enumeration of the chordless polygons through `root` below the state
(`path`, `last`).  `fuel` is the number of further extensions allowed. -/
def dfs {U : Type} (vis : List Nat → U → Bool × U) (cx : Ctx) (d : Array Nat) (gmax root : Nat) :
    Nat → List Nat → Option Nat → U → Bool × U
  | fuel, path, last, u =>
    match path with
    | [] => (true, u)
    | tail :: _ =>
      allM (fun c u => allM (fun x u =>
        match stepKind cx d gmax root path c x with
        | 0 => (true, u)
        | 1 =>
          (match fuel with
           | 0 => (true, u)
           | f + 1 => dfs vis cx d gmax root f (x :: path) (some c) u)
        | _ => vis (x :: path) u) (cx.row c) u) (nextChecks cx tail last) u

/-- A job: a state of the enumeration, or a closed polygon. -/
inductive Job where
  | st (root : Nat) (path : List Nat) (last : Option Nat)
  | poly (p : List Nat)
  deriving Inhabited

/-- One expansion step of a job. -/
def expand1 (cx : Ctx) (d : Array Nat) (gmax : Nat) : Job → List Job
  | .poly p => [.poly p]
  | .st root path last =>
    match path with
    | [] => []
    | tail :: _ =>
      (nextChecks cx tail last).flatMap (fun c => (cx.row c).filterMap (fun x =>
        match stepKind cx d gmax root path c x with
        | 0 => none
        | 1 => if path.length + 1 < gmax then some (.st root (x :: path) (some c)) else none
        | _ => some (.poly (x :: path))))

def expandN (cx : Ctx) (d : Array Nat) (gmax : Nat) : Nat → List Job → List Job
  | 0, js => js
  | D + 1, js => expandN cx d gmax D (js.flatMap (expand1 cx d gmax))

/-- The jobs: all states after `D` expansion steps from the roots `f·m`. -/
def frontier (cx : Ctx) (gmax D : Nat) : List Job :=
  (List.range (cx.n / cx.m)).flatMap (fun f =>
    let r := f * cx.m
    expandN cx (distTable cx r) gmax D [.st r [r] none])

def runJob {U : Type} (orc : Oracle U) (cx : Ctx) (W gmax : Nat) (z0 : St) (u0 : U) (E R r : Nat) :
    Job → U → Bool × U
  | .poly p, u => visit orc cx W z0 u0 E R r p u
  | .st root path last, u =>
    dfs (visit orc cx W z0 u0 E R r) cx (distTable cx root) gmax root (gmax - 1 - path.length)
      path last u

/-- Cubic Moore bound. -/
def mooreC (g : Nat) : Nat :=
  if g % 2 = 1 then 1 + 3 * (2 ^ (g / 2) - 1) else 2 * (2 ^ (g / 2) - 1)

/-- The largest polygon size that has to be enumerated for cutoff `W` (tested by `mooreOK`). -/
def gmaxOf (W : Nat) : Nat :=
  (List.range 40).foldl (fun acc g => if decide (3 ≤ g) && decide (mooreC g ≤ W) then g else acc) 2

def mooreOK (W : Nat) : Bool := decide (W < mooreC (gmaxOf W + 1))

/-- Everything that is computed once per run. -/
structure Prepared where
  cx : Ctx
  W : Nat
  gmax : Nat
  ok : Bool
  jobs : Array Job
  z0 : St

def prep (f : CodeFile) (W D : Nat) (sec : Sec) : Prepared :=
  let cx := mkCtx f sec
  let g := gmaxOf W
  { cx := cx, W := W, gmax := g, ok := mooreOK W, jobs := (frontier cx g D).toArray,
    z0 := zeros cx.n }

/-- Part `r` of `R`, at split depth `E`, of job `j`; `u0` is the initial oracle state. -/
def runPrepared {U : Type} (orc : Oracle U) (P : Prepared) (j E R r : Nat) (u0 : U) : Bool × U :=
  if !P.ok then (false, u0)
  else
    match P.jobs[j]? with
    | none => (false, u0)
    | some job => runJob orc P.cx P.W P.gmax P.z0 u0 E R r job u0

/-- Number of jobs for cutoff `W` at job depth `D`. -/
def numJobs (f : CodeFile) (W D : Nat) (sec : Sec) : Nat :=
  let P := prep f W D sec
  if P.ok then P.jobs.size else 1

/-! ## 7. The oracle (not trusted): a port of the solver's search state -/

/-- Counters reported per job. -/
structure Stats where
  nodes : Nat := 0
  roots : Nat := 0
  admitted : Nat := 0
  closed : Nat := 0
  logical : Nat := 0
  oddPrune : Nat := 0
  classPrune : Nat := 0
  cutPrune : Nat := 0
  dead : Nat := 0
  branch : Nat := 0
  cuts1 : Nat := 0
  cutsN : Nat := 0
  cutRows : Nat := 0
  unav : Nat := 0
  aborted : Nat := 0
  witness : List Nat := []
  rootLog : List String := []
  deriving Inhabited

@[inline] def popc64 (x : UInt64) : UInt64 :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (x * (0x0101010101010101 : UInt64)) >>> 56

/-- Index of the lowest set bit (64 for 0). -/
@[inline] def ctz64 (x : UInt64) : UInt64 := popc64 ((x &&& (0 - x)) - 1)

@[inline] def popcN (x : Nat) : Nat := (popc64 x.toUInt64).toNat

/-- `2 ^ j` for `j < 63`, without going through the big-number shift of `Nat`. -/
@[inline] def bitN (j : Nat) : Nat := ((1 : UInt64) <<< j.toUInt64).toNat
@[inline] def ctzN (x : Nat) : Nat := (ctz64 x.toUInt64).toNat

/-- Fold over the set bits of `x`, lowest first. -/
@[specialize] def foldBitsAux {β : Type} (f : β → Nat → β) : Nat → UInt64 → β → β
  | 0, _, b => b
  | fuel + 1, x, b =>
    if x == 0 then b else foldBitsAux f fuel (x &&& (x - 1)) (f b (ctz64 x).toNat)

@[inline] def foldBits {β : Type} (x : UInt64) (init : β) (f : β → Nat → β) : β :=
  foldBitsAux f 64 x init

/-- The search state of the solver (`struct Tree`), with its static tables. -/
structure TU where
  cx : Ctx
  mode : Nat            -- 0: `cycles.cpp` (code6), 1: `search.cpp` (code10)
  W : Nat
  w : Nat               -- weight of the checks
  ws : Nat              -- weight of the stabilizer rows
  mc : Nat
  ms : Nat
  cls : Nat             -- size of a class of checks (mode 1)
  rowsA : Array (Array Nat)
  colA : Array (Array Nat)
  stabS : Array (Array Nat)     -- stabilizer rows, sorted
  stabHalf : Array Nat
  memb : Array (Array Nat)      -- per qubit: 16·(stabilizer row) + position in the sorted row
  rule : Array Nat              -- forbidden positions, indexed by (first-half count, mask)
  rbase : Array Nat             -- per stabilizer row: offset of its table in `rule`
  ports : Array Nat             -- three per qubit: 16·check + position
  s : Array Nat
  odd : Array Nat
  idx : Array Nat               -- 0 = even, otherwise position in `odd` plus one
  ban : Array Nat               -- number of stabilizer rows forbidding the qubit
  use : Array Nat
  cl0 : Nat
  cl1 : Nat
  cl2 : Nat
  members : Array Nat
  adj : Array Nat
  dirty : Array Nat
  fail : Array Nat
  queried : Array Nat
  cached : Array Bool
  mark : Nat
  seedG : Nat
  pairs : Bool                  -- the third-hit rule is active for the current root
  rootViol : Nat
  unav : List (Nat × Wit)
  ech : Thunk (Array Nat)
  st : Stats
  nodes0 : Nat
  trace : Bool
  guide : Array Bool            -- optional: qubits to try first (changes the order only)
  nodeBudget : Nat              -- give up (verdict `false`) after this many nodes from one start; 0 = never
  deriving Inhabited

/-- Echelon form of the stabilizer rows with the combination that produced each vector: bit
`ms + q` is qubit `q`, bit `i < ms` is generator `i`.  The pivot is the highest qubit. -/
def buildEch (n ms : Nat) (stab : Array (List Nat)) : Array Nat := Id.run do
  let lim : Nat := 1 <<< ms
  let mut ech : Array Nat := Array.replicate n 0
  for i in [0:ms] do
    let mut a : Nat := 1 <<< i
    for q in stab.getD i [] do
      a := a ^^^ (1 <<< (ms + q))
    for _ in [0:n + 1] do
      if a < lim then break
      let p := Nat.log2 a - ms
      let e := ech.getD p 0
      if e == 0 then
        ech := ech.set! p a
        break
      a := a ^^^ e
  return ech

/-- The stabilizer rows whose sum is the set `s`, if it is in their span. -/
def reduceEch (ech : Array Nat) (n ms : Nat) (s : List Nat) : Option (List Nat) := Id.run do
  let lim : Nat := 1 <<< ms
  let mut a : Nat := 0
  for q in s do
    a := a ^^^ (1 <<< (ms + q))
  for _ in [0:n + 1] do
    if a < lim then break
    let p := Nat.log2 a - ms
    let e := ech.getD p 0
    if e == 0 then return none
    a := a ^^^ e
  if a < lim then return some ((List.range ms).filter (fun i => a.testBit i)) else return none

/-- Forbidden positions of a stabilizer row of weight `w` with `h` first-half qubits (sorted
first) when the positions in `mask` are selected. -/
def ruleEntry (w h mask : Nat) : Nat := Id.run do
  let mut bad := 0
  for j in [0:w] do
    if (mask >>> j) &&& 1 == 0 then
      let v := mask ||| (1 <<< j)
      let k := popcN v
      let hits := popcN (v &&& ((1 <<< h) - 1))
      if 2 * k > w || (2 * k == w && 2 * hits > h) then bad := bad ||| (1 <<< j)
  return bad

def TU.init (cx : Ctx) (W : Nat) : TU := Id.run do
  let n := cx.n
  let mc := cx.rows.size
  let ms := cx.stab.size
  let w := (cx.row 0).length
  let ws := (cx.stabRow 0).length
  let rowsA := cx.rows.map List.toArray
  let colA := cx.col.map List.toArray
  let stabS := cx.stab.map (fun r => (sortNat r).toArray)
  let stabHalf := stabS.map (fun r => r.foldl (fun a q => if q < cx.half then a + 1 else a) 0)
  let mut memb : Array (Array Nat) := Array.replicate n #[]
  for i in [0:ms] do
    let r := stabS[i]!
    for a in [0:r.size] do
      memb := memb.modify r[a]! (fun l => l.push (16 * i + a))
  let wsr := if ws ≤ 10 then ws else 0
  let mut rule : Array Nat := Array.replicate ((wsr + 1) <<< wsr) 0
  for h in [0:wsr + 1] do
    for mask in [0:1 <<< wsr] do
      rule := rule.set! ((h <<< wsr) + mask) (ruleEntry wsr h mask)
  let mut ports : Array Nat := Array.replicate (3 * n) 0
  for q in [0:n] do
    let cq := colA.getD q #[]
    for j in [0:3] do
      let c := cq.getD j 0
      let b := ((rowsA.getD c #[]).idxOf q)
      ports := ports.set! (3 * q + j) (16 * c + b)
  return {
    cx := cx, mode := if cx.budget then 1 else 0, W := W, w := if w ≤ 10 then w else 0, ws := wsr,
    mc := mc, ms := ms, cls := if mc / 3 == 0 then 1 else mc / 3,
    rowsA := rowsA, colA := colA, stabS := stabS, stabHalf := stabHalf, memb := memb, rule := rule,
    rbase := stabHalf.map (fun h => h <<< wsr),
    ports := ports,
    s := Array.mkEmpty 64, odd := Array.mkEmpty 256, idx := Array.replicate mc 0,
    ban := Array.replicate n 0, use := Array.replicate ms 0, cl0 := 0, cl1 := 0, cl2 := 0,
    members := Array.replicate mc 0, adj := Array.replicate 64 0, dirty := Array.replicate mc 0,
    fail := Array.replicate (16 * mc) 0, queried := Array.replicate n 0,
    cached := Array.replicate n false, mark := 0, seedG := 0, pairs := false, rootViol := 0, unav := [],
    ech := Thunk.mk (fun _ => buildEch n ms cx.stab), st := {}, nodes0 := 0, trace := false,
    guide := #[], nodeBudget := 0 }

@[inline] def TU.bumpClass (t : TU) (k : Nat) (up : Bool) : TU :=
  if k == 0 then { t with cl0 := if up then t.cl0 + 1 else t.cl0 - 1 }
  else if k == 1 then { t with cl1 := if up then t.cl1 + 1 else t.cl1 - 1 }
  else { t with cl2 := if up then t.cl2 + 1 else t.cl2 - 1 }

def TU.flip (t : TU) (c : Nat) : TU :=
  let p := t.idx[c]!
  if p == 0 then
    let t := if t.mode == 1 then t.bumpClass (c / t.cls) true else t
    let t := { t with idx := t.idx.set! c (t.odd.size + 1) }
    { t with odd := t.odd.push c }
  else
    let t := if t.mode == 1 then t.bumpClass (c / t.cls) false else t
    let r := t.odd.back!
    let t := { t with idx := (t.idx.set! r p).set! c 0 }
    { t with odd := (t.odd.set! (p - 1) r).pop }

/-- Update the stabilizer patterns and the counts of forbidding rows when `q` enters or leaves. -/
def TU.change (t : TU) (q : Nat) : TU := Id.run do
  let mut t := t
  let mq := t.memb[q]!
  for code in mq do
    let i := code / 16
    let j := code % 16
    let old := t.use[i]!
    let next := old ^^^ bitN j
    let base := t.rbase[i]!
    let after := t.rule[base + next]!
    let diff := t.rule[base + old]! ^^^ after
    t := { t with use := t.use.set! i next }
    if diff != 0 then
      let row := t.stabS[i]!
      for hh in [0:t.ws] do
        if (diff >>> hh) &&& 1 == 1 then
          let x := row[hh]!
          if (after >>> hh) &&& 1 == 1 then
            t := { t with ban := t.ban.modify x (· + 1) }
          else
            t := { t with ban := t.ban.modify x (· - 1) }
  return t

def TU.push (t : TU) (q : Nat) : TU :=
  let cq := t.colA[q]!
  let c0 := cq[0]!
  let c1 := cq[1]!
  let c2 := cq[2]!
  let t :=
    if t.seedG > 3 then
      let i := t.s.size
      let own : Nat := bitN i
      let near := t.members[c0]! ||| t.members[c1]! ||| t.members[c2]!
      let t := { t with members :=
        ((t.members.modify c0 (· ||| own)).modify c1 (· ||| own)).modify c2 (· ||| own) }
      let adj := foldBits near.toUInt64 (t.adj.set! i near) (fun adj j => adj.modify j (· ||| own))
      { t with adj := adj }
    else t
  let t := { t with s := t.s.push q }
  let t := t.change q
  ((t.flip c0).flip c1).flip c2

def TU.pop (t : TU) : TU :=
  let q := t.s.back!
  let t := { t with s := t.s.pop }
  let t := t.change q
  let cq := t.colA[q]!
  let c0 := cq[0]!
  let c1 := cq[1]!
  let c2 := cq[2]!
  let t :=
    if t.seedG > 3 then
      let i := t.s.size
      let own : Nat := bitN i
      let near := t.adj[i]!
      let t := { t with members :=
        ((t.members.modify c0 (· ^^^ own)).modify c1 (· ^^^ own)).modify c2 (· ^^^ own) }
      { t with adj := foldBits near.toUInt64 t.adj (fun adj j => adj.modify j (· ^^^ own)) }
    else t
  ((t.flip c0).flip c1).flip c2

/-- A stabilizer row that forbids `q` under the current patterns. -/
def TU.majWit (t : TU) (q : Nat) : Option Nat :=
  (t.memb[q]!).findSome? (fun code =>
    let i := code / 16
    let j := code % 16
    if (t.rule[t.rbase[i]! + t.use[i]!]! >>> j) &&& 1 == 1 then some i else none)

/-- The positions in `bits` together with their neighbours (`zone`). -/
partial def zoneLoop (adj : Array Nat) (bits out : UInt64) : UInt64 :=
  if bits == 0 then out
  else zoneLoop adj (bits &&& (bits - 1)) (out ||| (adj[(ctz64 bits).toNat]!).toUInt64)

@[inline] def zone (adj : Array Nat) (bits : UInt64) : UInt64 := zoneLoop adj bits bits

/-- Bidirectional search of `makesShortCycle`: the two sets meet within `d` expansions. -/
def bidir (adj : Array Nat) : Nat → UInt64 → UInt64 → Bool
  | 0, _, _ => false
  | d + 1, frm, to =>
    if popc64 frm < popc64 to then
      let frm := zone adj frm
      if frm &&& to != 0 then true else bidir adj d frm to
    else
      let to := zone adj to
      if frm &&& to != 0 then true else bidir adj d frm to

/-- A path of selected qubits from a qubit of check `a` (positions `pa`) to one of check `b`. -/
def TU.pathWit (t : TU) (a b : Nat) (pa pb : UInt64) (lim : Nat) : Wit := Id.run do
  let mut layers : Array UInt64 := #[pa]
  let mut cur := pa
  for _ in [0:lim] do
    if cur &&& pb != 0 then break
    cur := zone t.adj cur
    layers := layers.push cur
  let tt := layers.size - 1
  let mut v := (ctz64 (cur &&& pb)).toNat
  let mut path : List Nat := [t.s.getD v 0]
  for k in [0:tt] do
    let lay := layers[tt - 1 - k]!
    let u := (ctz64 ((t.adj.getD v 0).toUInt64 &&& lay)).toNat
    path := t.s.getD u 0 :: path
    v := u
  return .cyc a b path

/-- `makesShortCycle` with a witness (`none`: no shorter polygon found). -/
def TU.shortWit (t : TU) (q : Nat) : Option Wit :=
  if t.seedG ≤ 3 then none
  else
    let cq := t.colA[q]!
    let c0 := cq[0]!
    let c1 := cq[1]!
    let c2 := cq[2]!
    let p0 := (t.members[c0]!).toUInt64
    let p1 := (t.members[c1]!).toUInt64
    let p2 := (t.members[c2]!).toUInt64
    let pairs := t.pairs
    if pairs && (p0 &&& (p0 - 1)) != 0 then some (.third c0)
    else if pairs && (p1 &&& (p1 - 1)) != 0 then some (.third c1)
    else if pairs && (p2 &&& (p2 - 1)) != 0 then some (.third c2)
    else
      let lim := t.seedG - 3
      if p0 != 0 && p1 != 0 && bidir t.adj lim p0 p1 then some (t.pathWit c0 c1 p0 p1 lim)
      else if p0 != 0 && p2 != 0 && bidir t.adj lim p0 p2 then some (t.pathWit c0 c2 p0 p2 lim)
      else if p1 != 0 && p2 != 0 && bidir t.adj lim p1 p2 then some (t.pathWit c1 c2 p1 p2 lim)
      else none

/-- The arrays that `bound` changes at a node (kept apart from the large state record so that
they are updated in place). -/
structure Hot where
  dirty : Array Nat
  queried : Array Nat
  cached : Array Bool
  unav : List (Nat × Wit)
  deriving Inhabited

/-- Why `q` (free, not yet examined at this node) is not available, if it is not. -/
def TU.availWit (t : TU) (q : Nat) : Option Wit :=
  if t.ban[q]! != 0 then
    (match t.majWit q with
     | some i => some (.maj i)
     | none => none)
  else t.shortWit q

/-- Set the bit of `q` in the three rows through it. -/
@[inline] def chargeQ (t : TU) (dirty : Array Nat) (q : Nat) : Array Nat :=
  let b := 3 * q
  let p0 := t.ports[b]!
  let p1 := t.ports[b + 1]!
  let p2 := t.ports[b + 2]!
  let dirty := dirty.modify (p0 / 16) (· ||| bitN (p0 % 16))
  let dirty := dirty.modify (p1 / 16) (· ||| bitN (p1 % 16))
  dirty.modify (p2 / 16) (· ||| bitN (p2 % 16))

/-- Charge the available qubits of row `c` (`allocate`).  `available(q)` is evaluated in line:
free, not forbidden by a stabilizer row, no shorter polygon; a qubit found unavailable is
recorded with its witness.  The arrays are separate arguments so that they are updated in place. -/
partial def allocLoop (t : TU) (stt : St) (c : Nat) (row : Array Nat) (mark w j : Nat)
    (dirty queried : Array Nat) (cached : Array Bool) (unav : List (Nat × Wit)) : Hot :=
  if j < w then
    if (dirty[c]! >>> j) &&& 1 == 0 then
      let q := row[j]!
      if rd stt q == 0 then
        if queried[q]! == mark then
          if cached[q]! then
            allocLoop t stt c row mark w (j + 1) (chargeQ t dirty q) queried cached unav
          else allocLoop t stt c row mark w (j + 1) dirty queried cached unav
        else
          let queried := queried.set! q mark
          match t.availWit q with
          | none =>
            allocLoop t stt c row mark w (j + 1) (chargeQ t dirty q) queried (cached.set! q true) unav
          | some wit =>
            allocLoop t stt c row mark w (j + 1) dirty queried (cached.set! q false) ((q, wit) :: unav)
      else allocLoop t stt c row mark w (j + 1) dirty queried cached unav
    else allocLoop t stt c row mark w (j + 1) dirty queried cached unav
  else { dirty := dirty, queried := queried, cached := cached, unav := unav }

@[inline] def allocRow (t : TU) (stt : St) (c : Nat) (dirty queried : Array Nat)
    (cached : Array Bool) (unav : List (Nat × Wit)) : Hot :=
  allocLoop t stt c t.rowsA[c]! t.mark t.w 0 dirty queried cached unav

/-- Result of scanning one odd row: number of available qubits and the pivot statistic. -/
structure RowRes where
  avail : Nat
  common : Nat
  queried : Array Nat
  cached : Array Bool
  unav : List (Nat × Wit)
  deriving Inhabited

@[inline] def commonOf (t : TU) (c q : Nat) : Nat :=
  let cq := t.colA[q]!
  let a0 := cq[0]!
  let a1 := cq[1]!
  let a2 := cq[2]!
  (if a0 != c && t.idx[a0]! != 0 then 1 else 0) + (if a1 != c && t.idx[a1]! != 0 then 1 else 0) +
    (if a2 != c && t.idx[a2]! != 0 then 1 else 0)

partial def rowLoop (t : TU) (stt : St) (c : Nat) (row : Array Nat) (mark w j avail common : Nat)
    (queried : Array Nat) (cached : Array Bool) (unav : List (Nat × Wit)) : RowRes :=
  if j < w then
    let q := row[j]!
    if rd stt q == 0 then
      if queried[q]! == mark then
        if cached[q]! then
          rowLoop t stt c row mark w (j + 1) (avail + 1) (common + commonOf t c q) queried cached unav
        else rowLoop t stt c row mark w (j + 1) avail common queried cached unav
      else
        let queried := queried.set! q mark
        match t.availWit q with
        | none =>
          rowLoop t stt c row mark w (j + 1) (avail + 1) (common + commonOf t c q) queried
            (cached.set! q true) unav
        | some wit =>
          rowLoop t stt c row mark w (j + 1) avail common queried (cached.set! q false)
            ((q, wit) :: unav)
    else rowLoop t stt c row mark w (j + 1) avail common queried cached unav
  else { avail := avail, common := common, queried := queried, cached := cached, unav := unav }

mutual
/-- `clean(p, depth)`: expansion tree below the port `p`; the rows are appended to `list`.
`fail` is the cache of unsuccessful expansions. -/
partial def cleanP (t : TU) (dirty : Array Nat) (depth p : Nat) (list : Array Nat)
    (fail : Array Nat) : Bool × Array Nat × Array Nat :=
  let c := p / 16
  let bits := dirty[c]! &&& (65535 ^^^ bitN (p % 16))
  if bits == 0 then
    if list.size ≥ 150 then (false, list, fail) else (true, list.push c, fail)
  else if depth == 0 || list.size ≥ 150 || fail[p]! ≥ t.mark * 16 + depth then (false, list, fail)
  else cleanBits t dirty depth p c bits (list.push c) fail

partial def cleanBits (t : TU) (dirty : Array Nat) (depth p c bits : Nat) (list : Array Nat)
    (fail : Array Nat) : Bool × Array Nat × Array Nat :=
  if bits == 0 then (true, list, fail)
  else
    let j := ctzN bits
    let bits := bits &&& (bits - 1)
    let q := t.rowsA[c]![j]!
    let b3 := 3 * q
    let k := if t.ports[b3]! / 16 == c then 0 else if t.ports[b3 + 1]! / 16 == c then 1 else 2
    let a := t.ports[b3 + (k + 1) % 3]!
    let b := t.ports[b3 + (k + 2) % 3]!
    let da := dirty[a / 16]! &&& (65535 ^^^ bitN (a % 16))
    let db := dirty[b / 16]! &&& (65535 ^^^ bitN (b % 16))
    let fv := t.mark * 16 + depth
    if t.mode == 0 then
      if da == 0 && t.idx[a / 16]! == 0 && list.size < 150 then
        cleanBits t dirty depth p c bits (list.push (a / 16)) fail
      else if db == 0 && t.idx[b / 16]! == 0 && list.size < 150 then
        cleanBits t dirty depth p c bits (list.push (b / 16)) fail
      else if depth == 1 then (false, list, fail.modify p (fun v => max v fv))
      else
        let sw := popcN da > popcN db
        let a' := if sw then b else a
        let b' := if sw then a else b
        let old := list.size
        let r1 := if t.idx[a' / 16]! == 0 then cleanP t dirty (depth - 1) a' list fail
                  else (false, list, fail)
        if r1.1 then cleanBits t dirty depth p c bits r1.2.1 r1.2.2
        else
          let list := r1.2.1.shrink old
          let fail := r1.2.2
          let r2 := if t.idx[b' / 16]! == 0 then cleanP t dirty (depth - 1) b' list fail
                    else (false, list, fail)
          if r2.1 then cleanBits t dirty depth p c bits r2.2.1 r2.2.2
          else (false, r2.2.1, r2.2.2.modify p (fun v => max v fv))
    else
      if t.idx[a / 16]! == 0 && da == 0 && list.size < 150 then
        cleanBits t dirty depth p c bits (list.push (a / 16)) fail
      else if t.idx[b / 16]! == 0 && db == 0 && list.size < 150 then
        cleanBits t dirty depth p c bits (list.push (b / 16)) fail
      else if depth > 1 then
        let old := list.size
        let r1 := if t.idx[a / 16]! == 0 then cleanP t dirty (depth - 1) a list fail
                  else (false, list, fail)
        if r1.1 then cleanBits t dirty depth p c bits r1.2.1 r1.2.2
        else
          let list := r1.2.1.shrink old
          let fail := r1.2.2
          let r2 := if t.idx[b / 16]! == 0 then cleanP t dirty (depth - 1) b list fail
                    else (false, list, fail)
          if r2.1 then cleanBits t dirty depth p c bits r2.2.1 r2.2.2
          else (false, r2.2.1, r2.2.2.modify p (fun v => max v fv))
      else (false, list, fail.modify p (fun v => max v fv))
end

structure BoundRes where
  lb : Nat
  pivot : Nat
  dead : Bool
  cuts : Array (List Nat)
  unav : List (Nat × Wit)
  n1 : Nat
  nN : Nat
  nRows : Nat
  deriving Inhabited

/-- `bound`: odd checks without charged qubit, then cleaned odd checks; every cut is recorded.
The large record `t` is only read here; the arrays that change are local variables. -/
def TU.bound (t0 : TU) (stt : St) (left : Nat) : BoundRes × TU := Id.run do
  let queried0 := t0.queried
  let cached0 := t0.cached
  let fail0 := t0.fail
  let t := { t0 with mark := t0.mark + 1, queried := #[], cached := #[], fail := #[] }
  let mark := t.mark
  let mut dirty : Array Nat := Array.replicate t.mc 0
  let mut queried := queried0
  let mut cached := cached0
  let mut unav : List (Nat × Wit) := []
  let mut fail := fail0
  let mut lb := 0
  let mut best := 999
  let mut pivot := t.odd.getD 0 0
  let mut cuts : Array (List Nat) := Array.mkEmpty 64
  let mut n1 := 0
  let mut nN := 0
  let mut nRows := 0
  let mut dead := false
  let mut stop := false
  let nodd := t.odd.size
  for ii in [0:nodd] do
    let c := t.odd[ii]!
    let rr := rowLoop t stt c t.rowsA[c]! mark t.w 0 0 0 queried cached unav
    queried := rr.queried
    cached := rr.cached
    unav := rr.unav
    let avail := rr.avail
    let common := rr.common
    if avail == 0 then
      dead := true
      pivot := c
      stop := true
      break
    let value := avail * 8 + common
    if value < best then
      best := value
      pivot := c
    if dirty[c]! == 0 then
      lb := lb + 1
      cuts := cuts.push [c]
      n1 := n1 + 1
      if lb > left then
        stop := true
        break
      let h := allocRow t stt c dirty queried cached unav
      dirty := h.dirty
      queried := h.queried
      cached := h.cached
      unav := h.unav
  if !stop then
    for dd in [0:4] do
      let depth := dd + 1
      if lb + nodd * (4 - depth + 1) ≤ left then break
      for ii in [0:nodd] do
        let c := t.odd[ii]!
        let r := cleanP t dirty depth (16 * c + 15) (Array.mkEmpty 16) fail
        fail := r.2.2
        if r.1 then
          let list := r.2.1
          lb := lb + 1
          cuts := cuts.push list.toList
          nN := nN + 1
          nRows := nRows + list.size
          if lb > left then
            stop := true
            break
          for rr in list do
            let h := allocRow t stt rr dirty queried cached unav
            dirty := h.dirty
            queried := h.queried
            cached := h.cached
            unav := h.unav
      if stop then break
  let res : BoundRes :=
    { lb := if dead then left + 1 else lb, pivot := pivot, dead := dead,
      cuts := if dead then #[] else cuts, unav := unav, n1 := n1, nN := nN, nRows := nRows }
  return (res, { t with queried := queried, cached := cached, fail := fail })

/-- The plan at the current node (`grow` of the solver up to the choice of the pivot). -/
def TU.plan (t : TU) (stt : St) (left : Nat) : Plan × TU :=
  if t.rootViol != 0 then ({ kind := 1, aux := t.rootViol - 1 }, t)
  else if t.nodeBudget != 0 && t.st.nodes ≥ t.nodeBudget then
    ({ kind := 4 }, { t with st := { t.st with aborted := 1 } })
  else
    let t := { t with st := { t.st with nodes := t.st.nodes + 1 } }
    if t.odd.size == 0 then
      match reduceEch t.ech.get t.cx.n t.ms t.s.toList with
      | some combo =>
        ({ kind := 0, list := combo }, { t with st := { t.st with closed := t.st.closed + 1 } })
      | none =>
        ({ kind := 0, list := [] },
          { t with st := { t.st with logical := t.st.logical + 1, witness := t.s.toList } })
    else if t.mode == 0 && t.odd.size > 3 * left then
      ({ kind := 2, list := sortNat ((t.odd.extract 0 (3 * left + 1)).toList) },
        { t with st := { t.st with oddPrune := t.st.oddPrune + 1 } })
    else if t.mode == 1 && (t.cl0 > left || t.cl1 > left || t.cl2 > left) then
      let k := if t.cl0 > left then 0 else if t.cl1 > left then 1 else 2
      let rs := (t.odd.toList.filter (fun c => c / t.cls == k)).take (left + 1)
      ({ kind := 3, pivot := rs.headD 0, cuts := rs.map (fun c => [c]) },
        { t with st := { t.st with classPrune := t.st.classPrune + 1 } })
    else
      let bt := t.bound stt left
      let br := bt.1
      let t := bt.2
      let st := t.st
      let st := { st with unav := st.unav + br.unav.length, cuts1 := st.cuts1 + br.n1,
                          cutsN := st.cutsN + br.nN, cutRows := st.cutRows + br.nRows }
      let st :=
        if br.dead then { st with dead := st.dead + 1 }
        else if br.lb > left then { st with cutPrune := st.cutPrune + 1 }
        else { st with branch := st.branch + 1 }
      let pref := if t.guide.isEmpty then []
        else (t.cx.row br.pivot).filter (fun x => t.guide.getD x false)
      ({ kind := 3, pivot := br.pivot, cuts := br.cuts.toList, unav := br.unav, list := pref },
        { t with st := st })

def TU.load (t : TU) (root : List Nat) : TU := Id.run do
  let g := if t.W < 63 then root.length else 0
  let mut t := { t with seedG := g, pairs := t.mode == 1 && thirdOn g t.W, rootViol := 0 }
  let order := if t.mode == 0 then sortNat root else root
  for q in order do
    if t.rootViol == 0 && t.ban[q]! != 0 then
      match t.majWit q with
      | some i => t := { t with rootViol := i + 1 }
      | none => pure ()
    t := t.push q
  return t

/-- Add the counters of `b` (the final state of one growth run) to those of `a`.  The run of the
whole root (`s` back at the root when it ends) is counted as one root. -/
def TU.merge (a b : TU) : TU :=
  let x := a.st
  let y := b.st
  let whole := b.s.size == b.seedG || (b.seedG == 0 && b.W ≥ 63)
  let line :=
    if a.trace && whole then
      let adm : Nat := if b.rootViol == 0 then 1 else 0
      [(sortNat b.s.toList).foldl (fun acc q => acc ++ " " ++ toString q)
        ("R " ++ toString adm ++ " " ++ toString y.nodes)]
    else []
  { a with st :=
    { nodes := x.nodes + y.nodes,
      roots := x.roots + (if whole then 1 else 0),
      admitted := x.admitted + (if whole && b.rootViol == 0 then 1 else 0),
      closed := x.closed + y.closed, logical := x.logical + y.logical,
      oddPrune := x.oddPrune + y.oddPrune, classPrune := x.classPrune + y.classPrune,
      cutPrune := x.cutPrune + y.cutPrune, dead := x.dead + y.dead, branch := x.branch + y.branch,
      cuts1 := x.cuts1 + y.cuts1, cutsN := x.cutsN + y.cutsN, cutRows := x.cutRows + y.cutRows,
      unav := x.unav + y.unav, aborted := x.aborted + y.aborted,
      witness := if x.witness.isEmpty then y.witness else x.witness,
      rootLog := line ++ x.rootLog } }

def theOracle : Oracle TU :=
  { plan := TU.plan, push := TU.push, pop := TU.pop, load := TU.load, merge := TU.merge }

/-! ## 8. The functions that are run -/

/-- Part `r` of `R`, at split depth `E`, of job `j` at cutoff `W`, with the oracle giving up
after `B` nodes of one growth run (`B = 0`: never). -/
def checkPartB (f : CodeFile) (W D : Nat) (sec : Sec) (j E R r B : Nat) : Bool :=
  let P := prep f W D sec
  (runPrepared theOracle P j E R r { TU.init P.cx W with nodeBudget := B }).1

/-- Job `j` at cutoff `W`: `true` means that no root polygon of the job extends to a logical
operator of weight at most `W` (see `check06_sound`). -/
def checkJob (f : CodeFile) (W D : Nat) (sec : Sec) (j : Nat) : Bool :=
  checkPartB f W D sec j 0 1 0 0

end QEDVerify.Check06
