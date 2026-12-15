/-
Verified checker for the "short polygon" search on a code of column degree `deg ≥ 3` (code7:
`deg = 4`): everything the executable runs.  It is `Check06Def.lean` (column degree 3) with the
changes listed below; the soundness proof is to be ported from `Check06*.lean`.

This module imports neither Mathlib nor the rest of `QEDVerify`.

## How the checker is organised

*Trusted part* (sections 1–6):

* `checkInput` tests on the file what the rules assume: entries in range, rows without repeated
  qubits, the table `col` of the `deg` checks through each qubit (`deg ≥ 3`, the length of the
  first column), that the first `rows.size / deg` checks contain every qubit exactly once (a
  covering class: every undetectable support is even), no two qubits on two common checks,
  commutation of checks and stabilizer rows, and that the fibre shift of length `m` preserves both
  row sets and the first half of the qubits.
* `checkExchange` tests a permutation of the qubits that exchanges the two row sets (so that one
  sector suffices).
* The roots are the chordless polygons with at most `gmaxOf deg W` qubits (Moore bound of a
  `deg`-regular graph), enumerated by `dfs` from the qubits `f·m` (one per fibre); a polygon is
  handed to the growth phase only if its name is the least among its translated and reflected
  names (`isCanon`).
* `grow` extends a partial support `s` (state array `stt`: 0 free, 1 selected, 2 excluded).  At
  each node it asks the *oracle* for a `Plan` and verifies what the plan claims before using it:
    - `kind = 0`: `s` is closed and a sum of stabilizer rows (`closedOK`, the rows are listed);
    - `kind = 1`: `s` already meets a stabilizer row in more than the majority rule allows;
    - `kind = 2`: more than `deg·left` odd checks (listed, verified one by one);
    - otherwise: a list of qubits that cannot be added, each with a witness (`Wit`: stabilizer
      majority, a shorter polygon), then an odd check `pivot`, and a list of cuts (lists of
      checks) verified by `pack` to be odd on `s` and pairwise disjoint on the free qubits.  If
      there are more cuts than qubits left the node is closed, otherwise the search branches on
      the free qubits of the pivot (those listed in `plan.list` first, which only changes the
      order), excluding each tried qubit for the later siblings (`loopC`).

Differences of the trusted part from `Check06Def.lean`: `Ctx.deg` (set in `mkCtx`, used by
`colOK`, `checkInput`, `oddCount`, `prep`); `coverOK`; `rowsInto`, `invList`, `checkExchange`;
`mooreD`, `gmaxOf`, `mooreOK` take the degree; the third-hit rule (`Wit.third`, `thirdOn`,
`thirdForbid`) is removed.  Everything else in sections 1–6 and 8 is textually the same.

*Untrusted part* (section 7): the oracle `theOracle`, the solver's data structures for column
degree `deg` (`polygon.cpp`: the incremental stabilizer tables, the `members`/`adj` masks, `bound`
with `allocate` and `clean`; from `repeat.cpp`: the peeling cuts of `erasureCut`).  It only
proposes plans.  The soundness theorem is proved for every oracle, so nothing in section 7 has to
be believed.

A job is one state of the root enumeration after `D` expansion steps (`frontier`), or one polygon
that closes before that depth.  A job with a very large growth tree can be run in parts
(`checkPart`): the top `E` levels of the growth from each root are searched in every part, and the
nodes left open at that depth are distributed by their number modulo `R`.
-/

namespace QEDVerify.Check07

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
  deg : Nat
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
    stab := S.toArray, budget := (C.headD []).length != 6,
    deg := ((mkCol f.n C).getD 0 []).length }

def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- Entries below `n`, no repeated entry. -/
def rowsWF (n : Nat) (rows : List (List Nat)) : Bool :=
  rows.all (fun r => r.all (fun q => decide (q < n)) && nodupB r)

/-- The column table lists, for every qubit, exactly the checks through it, and there are
`cx.deg` of them. -/
def colOK (cx : Ctx) : Bool :=
  cx.col.size == cx.n &&
  (List.range cx.n).all (fun q =>
    let l := cx.colOf q
    l.length == cx.deg && nodupB l &&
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

/-- The first `rows.size / deg` checks contain every qubit exactly once (a covering class, which
makes every undetectable support even). -/
def coverOK (cx : Ctx) : Bool :=
  let k := cx.rows.size / cx.deg
  (List.range cx.n).all (fun q => ((cx.colOf q).filter (fun c => decide (c < k))).length == 1)

/-- Everything the rules assume about the input. -/
def checkInput (f : CodeFile) (sec : Sec) : Bool :=
  let cx := mkCtx f sec
  let C := checks f sec
  let S := stabs f sec
  decide (0 < cx.m) && f.n % cx.m == 0 && (f.n / 2) % cx.m == 0 &&
  rowsWF f.n C && rowsWF f.n S && C.all (fun r => decide (2 ≤ r.length)) &&
  decide (3 ≤ cx.deg) && colOK cx && coverOK cx && squareFreeOK cx && commOK cx &&
  rowsClosed C (shiftQ cx.m) && rowsClosed C (unshiftQ cx.m) &&
  rowsClosed S (shiftQ cx.m) && rowsClosed S (unshiftQ cx.m)

/-- Every row of `A`, mapped by `g`, is (as a set) a row of `B`. -/
def rowsInto (A B : List (List Nat)) (g : Nat → Nat) : Bool :=
  A.all (fun r => B.any (fun r2 => sameSet r2 (r.map g)))

/-- The list `l` with `l[pi[x]] = x` for `x < n` (the inverse, if `pi` is a permutation; whatever
is returned is tested by `checkExchange`). -/
def invList (n : Nat) (pi : List Nat) : List Nat :=
  ((List.range n).foldl (fun (a : Array Nat) x => a.setIfInBounds (pi.getD x 0) x)
    (Array.replicate n 0)).toList

/-- Sector exchange: `pi` (qubit `x` goes to `pi[x]`) is a permutation of the qubits, and it and
its inverse map the rows of `hx` to rows of `hz` and the rows of `hz` to rows of `hx`. -/
def checkExchange (f : CodeFile) (pi : List Nat) : Bool :=
  let pinv := invList f.n pi
  let g : Nat → Nat := fun x => pi.getD x 0
  let h : Nat → Nat := fun y => pinv.getD y 0
  pi.length == f.n && pi.all (fun y => decide (y < f.n)) && nodupB pi &&
  pinv.length == f.n && pinv.all (fun x => decide (x < f.n)) &&
  (List.range f.n).all (fun x => h (g x) == x && g (h x) == x) &&
  rowsInto f.hx f.hz g && rowsInto f.hz f.hx g &&
  rowsInto f.hx f.hz h && rowsInto f.hz f.hx h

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

def witOK (cx : Ctx) (g W : Nat) (stt : St) (q : Nat) : Wit → Bool
  | .maj i => majForbid cx stt i q
  | .cyc a b path => cycForbid cx g stt q a b path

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

/-- More than `deg·left` different odd checks. -/
def oddCount (cx : Ctx) (stt : St) (left : Nat) (odds : List Nat) : Bool :=
  strictInc odds && odds.all (fun c => decide (c < cx.rows.size) && rowOdd cx stt c) &&
    decide (cx.deg * left < odds.length)

/-- Signature of a qubit: XOR of the labels of the checks through it. -/
def sigOf (cx : Ctx) (lam : Array Nat) (q : Nat) : Nat :=
  (cx.colOf q).foldl (fun a r => a ^^^ lam.getD r 0) 0

/-- Label test at outside budget `e ≤ 2` (`C` = state after `pack`: 1 selected, 2 excluded, 3 free and
charged, 0 free): the labels vanish on every charged free qubit, the labels of the odd checks add up
to `T ≠ 0`, and `T` is not the signature of a free qubit (if `e ≥ 1`) nor the sum of the signatures of
two free qubits (if `e = 2`).  The table `tbl` (signatures by residue) only speeds up the exact
membership tests `T ∈ sigs` and `s ^^^ T ∈ sigs`. -/
def labelPrune (cx : Ctx) (stt C : St) (e : Nat) (lam : Array Nat) : Bool :=
  !lam.isEmpty && decide (e ≤ 2) &&
  (List.range cx.n).all (fun q => rd C q != 3 || sigOf cx lam q == 0) &&
  (let T := (List.range cx.n).foldl
      (fun a q => if rd stt q == 1 then a ^^^ sigOf cx lam q else a) 0
   T != 0 &&
   (e == 0 ||
    (let sigs := (((List.range cx.n).filter (fun q => rd stt q == 0)).map (sigOf cx lam)).filter
        (fun s => s != 0)
     let tbl := sigs.foldl (fun (m : Array (List Nat)) s => m.modify (s % 4093) (fun l => s :: l))
        (Array.replicate 4093 [])
     !(tbl.getD (T % 4093) []).contains T &&
       (e == 1 || sigs.all (fun s => !(tbl.getD ((s ^^^ T) % 4093) []).contains (s ^^^ T))))))

/-! ## 5. Growth -/

/-- What the oracle proposes at a node.  Nothing in it is trusted. -/
structure Plan where
  kind : Nat := 3
  aux : Nat := 0
  list : List Nat := []
  unav : List (Nat × Wit) := []
  cuts : List (List Nat) := []
  pivot : Nat := 0
  labels : Array Nat := #[]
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
                else if labelPrune cx stt1 C (left' + 1 - t) plan.labels then (true, u, [])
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

/-- Moore bound for a `d`-regular graph of girth `g`. -/
def mooreD (d g : Nat) : Nat :=
  if g % 2 = 1 then 1 + d * ((List.range (g / 2)).foldl (fun a i => a + (d - 1) ^ i) 0)
  else 2 * ((List.range (g / 2)).foldl (fun a i => a + (d - 1) ^ i) 0)

/-- The largest polygon size that has to be enumerated for cutoff `W` (tested by `mooreOK`). -/
def gmaxOf (d W : Nat) : Nat :=
  (List.range 40).foldl (fun acc g => if decide (3 ≤ g) && decide (mooreD d g ≤ W) then g else acc) 2

def mooreOK (d W : Nat) : Bool := decide (W < mooreD d (gmaxOf d W + 1))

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
  let g := gmaxOf cx.deg W
  { cx := cx, W := W, gmax := g, ok := mooreOK cx.deg W, jobs := (frontier cx g D).toArray,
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

/-! ## 7. The oracle (not trusted): the solver's search state for column degree `deg` -/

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
  cutsP : Nat := 0
  peelRows : Nat := 0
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

/-- The search state of the solver (`struct Tree` of `polygon.cpp` / `repeat.cpp`), with its
static tables and the parameters of the bound. -/
structure TU where
  cx : Ctx
  W : Nat
  deg : Nat             -- column degree
  w : Nat               -- weight of the checks
  ws : Nat              -- weight of the stabilizer rows
  mc : Nat
  ms : Nat
  cls : Nat             -- size of a class of checks
  classOK : Bool        -- the checks through a qubit lie in different classes
  rowsA : Array (Array Nat)
  colA : Array (Array Nat)
  stabS : Array (Array Nat)     -- stabilizer rows, sorted
  stabHalf : Array Nat
  memb : Array (Array Nat)      -- per qubit: 16·(stabilizer row) + position in the sorted row
  rule : Array Nat              -- forbidden positions, indexed by (first-half count, mask)
  rbase : Array Nat             -- per stabilizer row: offset of its table in `rule`
  ports : Array Nat             -- `deg` per qubit: 16·check + position
  s : Array Nat
  odd : Array Nat
  idx : Array Nat               -- 0 = even, otherwise position in `odd` plus one
  ban : Array Nat               -- number of stabilizer rows forbidding the qubit
  use : Array Nat
  cl : Array Nat                -- number of odd checks per class
  members : Array Nat
  adj : Array Nat
  fail : Array Nat
  queried : Array Nat
  cached : Array Bool
  mark : Nat
  seedG : Nat
  rootViol : Nat
  ech : Thunk (Array Nat)
  zero : St
  st : Stats
  trace : Bool
  guide : Array Bool            -- optional: qubits to try first (changes the order only)
  nodeBudget : Nat              -- give up (verdict `false`) after this many nodes from one start; 0 = never
  -- Parameters of the bound.  `TU.init` sets the values used for the runs (2, 2, 5, 2, 1, 1);
  -- (4, 0, 0, 0, 0, 0) is the behaviour of the solver's `polygon.cpp` (agreement test).
  maxDepth : Nat                -- depth of `clean` (the solver's `MAXDEPTH` / `DEPTH`)
  brk : Nat                     -- when to stop cleaning: 0 as `polygon.cpp`, 1 as `repeat.cpp`, 2 never
  gap : Nat                     -- peeling cuts when `left - lb < gap` (0 = never; the solver's `GAP` + 1)
  pivotRule : Nat               -- 0 `polygon.cpp`, 1 fewest available, 2 fewest children after the budget rule
  order : Nat                   -- candidate order: 0 row order, 1 most odd checks first, 2 fewest first
  cord : Nat                    -- cleaning: 0 odd checks in the order of the list, 1 fewest charged qubits first
  -- Label test (`fewExtra` of `repeat.cpp`), used in the peeling phase (`gap ≠ 0`).
  lab : Nat                     -- largest outside budget at which labels are tried (0 = never)
  lexact : Bool                 -- the trusted test compares signatures exactly (otherwise residues mod 4093)
  ltries : Nat                  -- sets of random labels tried when the test fails by a residue collision
  rnd : Array Nat               -- random labels below 2^62: `ltries` per check
  labelPend : Bool              -- the last plan carried labels (a `push` right after it: the certificate failed)
  poison : Bool                 -- a label certificate failed: give up with verdict `false`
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

/-- Pseudo-random numbers below 2^62 (never 0). -/
def rndTable (k : Nat) : Array Nat := Id.run do
  let mut x : UInt64 := 3947101
  let mut a : Array Nat := Array.mkEmpty k
  for _ in [0:k] do
    x := x * 6364136223846793005 + 1442695040888963407
    let y := x ^^^ (x >>> 29)
    a := a.push (((y >>> 2).toNat) ||| 1)
  return a

def TU.init (cx : Ctx) (W : Nat) : TU := Id.run do
  let n := cx.n
  let mc := cx.rows.size
  let ms := cx.stab.size
  let deg := cx.deg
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
  let mut ports : Array Nat := Array.replicate (deg * n) 0
  for q in [0:n] do
    let cq := colA.getD q #[]
    for j in [0:deg] do
      let c := cq.getD j 0
      let b := ((rowsA.getD c #[]).idxOf q)
      ports := ports.set! (deg * q + j) (16 * c + b)
  let cls := if mc / deg == 0 then 1 else mc / deg
  let classOK := mc % cls == 0 && colA.all (fun cq => nodupB (cq.toList.map (fun c => c / cls)))
  return {
    cx := cx, W := W, deg := deg, w := if w ≤ 10 then w else 0, ws := wsr,
    mc := mc, ms := ms, cls := cls, classOK := classOK,
    rowsA := rowsA, colA := colA, stabS := stabS, stabHalf := stabHalf, memb := memb, rule := rule,
    rbase := stabHalf.map (fun h => h <<< wsr),
    ports := ports,
    s := Array.mkEmpty 64, odd := Array.mkEmpty 256, idx := Array.replicate mc 0,
    ban := Array.replicate n 0, use := Array.replicate ms 0, cl := Array.replicate (mc / cls + 1) 0,
    members := Array.replicate mc 0, adj := Array.replicate 64 0,
    fail := Array.replicate (16 * mc) 0, queried := Array.replicate n 0,
    cached := Array.replicate n false, mark := 0, seedG := 0, rootViol := 0,
    ech := Thunk.mk (fun _ => buildEch n ms cx.stab), zero := zeros n, st := {}, trace := false,
    guide := #[], nodeBudget := 0, maxDepth := 2, brk := 2, gap := 5, pivotRule := 2, order := 1,
    cord := 1, lab := 2, lexact := true, ltries := 1,
    rnd := rndTable (3 * mc), labelPend := false, poison := false }

def TU.flip (t : TU) (c : Nat) : TU :=
  let p := t.idx[c]!
  let k := c / t.cls
  if p == 0 then
    let t := { t with cl := t.cl.modify k (· + 1) }
    let t := { t with idx := t.idx.set! c (t.odd.size + 1) }
    { t with odd := t.odd.push c }
  else
    let t := { t with cl := t.cl.modify k (· - 1) }
    let r := t.odd.back!
    let t := { t with idx := (t.idx.set! r p).set! c 0 }
    { t with odd := (t.odd.set! (p - 1) r).pop }

partial def flipAll (t : TU) (cq : Array Nat) (k : Nat) : TU :=
  if k < cq.size then flipAll (t.flip cq[k]!) cq (k + 1) else t

/-- One stabilizer row changes its pattern: adjust the counts of forbidding rows. -/
partial def banLoop (row : Array Nat) (after diff : Nat) (ban : Array Nat) : Array Nat :=
  if diff == 0 then ban
  else
    let hh := ctzN diff
    let x := row[hh]!
    let ban := if (after >>> hh) &&& 1 == 1 then ban.modify x (· + 1) else ban.modify x (· - 1)
    banLoop row after (diff &&& (diff - 1)) ban

partial def changeLoop (t : TU) (mq : Array Nat) (k : Nat) (use ban : Array Nat) :
    Array Nat × Array Nat :=
  if k < mq.size then
    let code := mq[k]!
    let i := code / 16
    let old := use[i]!
    let next := old ^^^ bitN (code % 16)
    let base := t.rbase[i]!
    let after := t.rule[base + next]!
    let diff := t.rule[base + old]! ^^^ after
    let use := use.set! i next
    if diff != 0 then changeLoop t mq (k + 1) use (banLoop t.stabS[i]! after diff ban)
    else changeLoop t mq (k + 1) use ban
  else (use, ban)

/-- Update the stabilizer patterns and the counts of forbidding rows when `q` enters or leaves. -/
def TU.change (t : TU) (q : Nat) : TU :=
  let use := t.use
  let ban := t.ban
  let t := { t with use := #[], ban := #[] }
  let r := changeLoop t t.memb[q]! 0 use ban
  { t with use := r.1, ban := r.2 }

/-- The selected qubits on the checks of `cq` (as a mask of positions); position `own` is added
to (or removed from) these checks. -/
partial def membLoop (cq : Array Nat) (own k near : Nat) (members : Array Nat) : Nat × Array Nat :=
  if k < cq.size then
    let c := cq[k]!
    let mm := members[c]!
    membLoop cq own (k + 1) (near ||| mm) (members.set! c (mm ^^^ own))
  else (near, members)

def TU.push (t : TU) (q : Nat) : TU :=
  let t := if t.labelPend then { t with labelPend := false, poison := true } else t
  let cq := t.colA[q]!
  let t :=
    if t.seedG > 3 then
      let i := t.s.size
      let own : Nat := bitN i
      let members := t.members
      let t := { t with members := #[] }
      let r := membLoop cq own 0 0 members
      let near := r.1
      let adj := foldBits near.toUInt64 (t.adj.set! i near) (fun adj j => adj.modify j (· ||| own))
      { t with members := r.2, adj := adj }
    else t
  let t := { t with s := t.s.push q }
  let t := t.change q
  flipAll t cq 0

def TU.pop (t : TU) : TU :=
  let q := t.s.back!
  let t := { t with s := t.s.pop, labelPend := false }
  let t := t.change q
  let cq := t.colA[q]!
  let t :=
    if t.seedG > 3 then
      let i := t.s.size
      let own : Nat := bitN i
      let near := t.adj[i]!
      let members := t.members
      let t := { t with members := #[] }
      let r := membLoop cq own 0 0 members
      { t with members := r.2,
               adj := foldBits near.toUInt64 t.adj (fun adj j => adj.modify j (· ^^^ own)) }
    else t
  flipAll t cq 0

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

/-- The pairs of checks through `q` (positions `a < b` in its column), in the solver's order. -/
partial def shortLoop (t : TU) (cq : Array Nat) (lim a b : Nat) : Option Wit :=
  if a + 1 ≥ cq.size then none
  else if b ≥ cq.size then shortLoop t cq lim (a + 1) (a + 2)
  else
    let ca := cq[a]!
    let pa := (t.members[ca]!).toUInt64
    if pa == 0 then shortLoop t cq lim (a + 1) (a + 2)
    else
      let cb := cq[b]!
      let pb := (t.members[cb]!).toUInt64
      if pb != 0 && bidir t.adj lim pa pb then some (t.pathWit ca cb pa pb lim)
      else shortLoop t cq lim a (b + 1)

/-- `makesShortCycle` with a witness (`none`: no shorter polygon found). -/
def TU.shortWit (t : TU) (q : Nat) : Option Wit :=
  if t.seedG ≤ 3 then none else shortLoop t t.colA[q]! (t.seedG - 3) 0 1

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

/-- `dirty` has one mask per check (charged positions), followed by a log: the checks in the
order in which they received their first charged qubit (used by the peeling). -/
partial def chargeLoop (ports : Array Nat) (b k : Nat) (dirty : Array Nat) : Array Nat :=
  if k == 0 then dirty
  else
    let p := ports[b + k - 1]!
    let r := p / 16
    let old := dirty[r]!
    let dirty := dirty.set! r (old ||| bitN (p % 16))
    chargeLoop ports b (k - 1) (if old == 0 then dirty.push r else dirty)

/-- Set the bit of `q` in the rows through it. -/
@[inline] def chargeQ (t : TU) (dirty : Array Nat) (q : Nat) : Array Nat :=
  chargeLoop t.ports (t.deg * q) t.deg dirty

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

/-- Number of odd checks through `q` other than `c`. -/
partial def commonLoop (t : TU) (c : Nat) (cq : Array Nat) (k acc : Nat) : Nat :=
  if k < cq.size then
    let a := cq[k]!
    commonLoop t c cq (k + 1) (if a != c && t.idx[a]! != 0 then acc + 1 else acc)
  else acc

@[inline] def commonOf (t : TU) (c q : Nat) : Nat := commonLoop t c t.colA[q]! 0 0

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

/-- Index of check `c` among the ports `b, b + 1, …` of a qubit. -/
partial def ownIdx (t : TU) (c b k : Nat) : Nat :=
  if k + 1 ≥ t.deg then k
  else if t.ports[b + k]! / 16 == c then k else ownIdx t c b (k + 1)

/-- The first even check through the qubit with ports `b …` after position `k0` (cyclically)
whose only charged qubit is this one: the check plus one, or 0. -/
partial def directRow (t : TU) (dirty : Array Nat) (b k0 i : Nat) : Nat :=
  if i ≥ t.deg then 0
  else
    let a := t.ports[b + (k0 + i) % t.deg]!
    let r := a / 16
    if t.idx[r]! == 0 && (dirty[r]! &&& (65535 ^^^ bitN (a % 16))) == 0 then r + 1
    else directRow t dirty b k0 (i + 1)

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
    let b := t.deg * q
    let k0 := ownIdx t c b 0
    let dr := if list.size < 150 then directRow t dirty b k0 1 else 0
    if dr != 0 then cleanBits t dirty depth p c bits (list.push (dr - 1)) fail
    else if depth > 1 then cleanTry t dirty depth p c bits b k0 1 list.size list fail
    else (false, list, fail.modify p (fun v => max v (t.mark * 16 + depth)))

partial def cleanTry (t : TU) (dirty : Array Nat) (depth p c bits b k0 i old : Nat)
    (list : Array Nat) (fail : Array Nat) : Bool × Array Nat × Array Nat :=
  if i ≥ t.deg then (false, list, fail.modify p (fun v => max v (t.mark * 16 + depth)))
  else
    let a := t.ports[b + (k0 + i) % t.deg]!
    if t.idx[a / 16]! == 0 then
      let r := cleanP t dirty (depth - 1) a (list.shrink old) fail
      if r.1 then cleanBits t dirty depth p c bits r.2.1 r.2.2
      else cleanTry t dirty depth p c bits b k0 (i + 1) old r.2.1 r.2.2
    else cleanTry t dirty depth p c bits b k0 (i + 1) old list fail
end

/-- Result of the peeling (`TU.peel`). -/
structure PeelSt where
  confl : Array Nat       -- conflicts: check · (n + 1) + number of qubits assigned before
  live : Array Nat        -- per check: unassigned charged positions (and the parity bit 65536)
  queue : Array Nat
  which : Array Nat       -- per assigned qubit: the check that determined it
  assigned : Array Nat
  deriving Inhabited

/-- Set the parity bit (65536) of the odd checks. -/
partial def peelOdd (odd : Array Nat) (i : Nat) (live : Array Nat) : Array Nat :=
  if i < odd.size then peelOdd odd (i + 1) (live.modify odd[i]! (· ||| 65536)) else live

/-- Remove from the log of `dirty` the checks that have more than one charged qubit (they never
come back) and queue the others. -/
partial def peelLog (i o : Nat) (dirty queue : Array Nat) : Array Nat × Array Nat :=
  if i < dirty.size then
    let r := dirty[i]!
    let msk := dirty[r]!
    if msk &&& (msk - 1) == 0 then peelLog (i + 1) (o + 1) (dirty.set! o r) (queue.push r)
    else peelLog (i + 1) o dirty queue
  else (dirty.shrink o, queue)

/-- Unit propagation.  `k` ports of the qubit with ports `b …` (value `one`) are still to be
updated; then the next queued check is taken, until the queue is empty or `m` conflicts are
found.  A check that is left without unassigned charged qubit and with parity 1 is a conflict. -/
partial def peelRun (t : TU) (n1 m qi k b one : Nat) (live queue which assigned confl : Array Nat) :
    PeelSt :=
  if k != 0 then
    let p := t.ports[b + k - 1]!
    let r := p / 16
    let nv := (live[r]! ^^^ bitN (p % 16)) ^^^ one
    let live := live.set! r nv
    let nm := nv &&& 65535
    if nm &&& (nm - 1) == 0 then
      if nm != 0 then peelRun t n1 m qi (k - 1) b one live (queue.push r) which assigned confl
      else if nv != 0 then
        peelRun t n1 m qi (k - 1) b one live queue which assigned (confl.push (r * n1 + assigned.size))
      else peelRun t n1 m qi (k - 1) b one live queue which assigned confl
    else peelRun t n1 m qi (k - 1) b one live queue which assigned confl
  else if qi ≥ queue.size || confl.size ≥ m then
    { confl := confl, live := live, queue := queue, which := which, assigned := assigned }
  else
    let c := queue[qi]!
    let v := live[c]!
    let msk := v &&& 65535
    if msk == 0 then peelRun t n1 m (qi + 1) 0 0 0 live queue which assigned confl
    else
      let q := t.rowsA[c]![ctzN msk]!
      peelRun t n1 m (qi + 1) t.deg (t.deg * q) (v &&& 65536) live queue (which.set! q c)
        (assigned.push q) confl

partial def togRow (row : Array Nat) (j : Nat) (sup : St) : St :=
  if j < row.size then
    let x := row[j]!
    togRow row (j + 1) (wr sup x (rd sup x ^^^ 1))
  else sup

/-- Reverse pass: the checks needed to cancel the first `i` assigned qubits in the sum. -/
partial def peelBack (t : TU) (which assigned : Array Nat) (i : Nat) (sup : St) (rows : Array Nat) :
    St × Array Nat :=
  if i == 0 then (sup, rows)
  else
    let q := assigned[i - 1]!
    if rd sup q == 1 then
      let c := which[q]!
      peelBack t which assigned (i - 1) (togRow t.rowsA[c]! 0 sup) (rows.push c)
    else peelBack t which assigned (i - 1) sup rows

/-- Peeling of the charged columns (rule R13 of `repeat.cpp`, `erasureCut`): unit propagation
on the system "charged qubits of a check sum to its parity".  A check that it leaves without
unassigned charged qubit and with parity 1 is a conflict; for a conflict, `peelBack` gives the
checks whose sum is odd on the support and avoids every qubit charged at the time of the call.
`queue` holds the checks with exactly one charged qubit; `which` is a scratch array. -/
def TU.peel (t : TU) (dirty which queue confl : Array Nat) : PeelSt :=
  peelRun t (t.cx.n + 1) 1 0 0 0 0 (peelOdd t.odd 0 dirty) queue which (Array.mkEmpty 64)
    (confl.shrink 0)

/-- No qubit in the sum of the checks `rows` (odd entries of `sup`) is charged. -/
partial def peelValid (t : TU) (dirty : Array Nat) (rows : Array Nat) (i j : Nat) (sup : St) : Bool :=
  if i < rows.size then
    let row := t.rowsA[rows[i]!]!
    if j < row.size then
      let x := row[j]!
      if rd sup x == 1 then
        let p := t.ports[t.deg * x]!
        if (dirty[p / 16]! >>> (p % 16)) &&& 1 == 1 then false
        else peelValid t dirty rows i (j + 1) sup
      else peelValid t dirty rows i (j + 1) sup
    else peelValid t dirty rows (i + 1) 0 sup
  else true

partial def peelClear (t : TU) (rows : Array Nat) (i j : Nat) (sup : St) : St :=
  if i < rows.size then
    let row := t.rowsA[rows[i]!]!
    if j < row.size then peelClear t rows i (j + 1) (wr sup row[j]! 0)
    else peelClear t rows (i + 1) 0 sup
  else sup

/-- Number of free available qubits in the sum of the checks `rows` (the odd entries of `sup`,
which are cleared). -/
partial def peelWeight (t : TU) (stt : St) (queried : Array Nat) (cached : Array Bool)
    (rows : Array Nat) (i j acc : Nat) (sup : St) : Nat × St :=
  if i < rows.size then
    let row := t.rowsA[rows[i]!]!
    if j < row.size then
      let x := row[j]!
      if rd sup x == 1 then
        peelWeight t stt queried cached rows i (j + 1)
          (if rd stt x == 0 && queried[x]! == t.mark && cached[x]! then acc + 1 else acc) (wr sup x 0)
      else peelWeight t stt queried cached rows i (j + 1) acc sup
    else peelWeight t stt queried cached rows (i + 1) 0 acc sup
  else (acc, sup)

/-- XOR of the labels of the checks through the qubit with ports `b …`. -/
partial def sigLoop (t : TU) (lam : Array Nat) (b k acc : Nat) : Nat :=
  if k == 0 then acc else sigLoop t lam b (k - 1) (acc ^^^ lam[t.ports[b + k - 1]! / 16]!)

/-- Labels before back-substitution: 0 on the checks that keep an unassigned charged qubit,
random elsewhere (`off`: which set of random labels). -/
partial def labInit (t : TU) (live : Array Nat) (off c : Nat) (lam : Array Nat) : Array Nat :=
  if c < t.mc then
    labInit t live off (c + 1) (lam.push (if live[c]! &&& 65535 != 0 then 0 else t.rnd[off + c]!))
  else lam

/-- Back-substitution in reverse order of assignment: the label of the check that determined a
qubit becomes the sum of the labels of the other checks through it, so that the signature of
every charged qubit is 0. -/
partial def labBack (t : TU) (which assigned : Array Nat) (i : Nat) (lam : Array Nat) : Array Nat :=
  if i == 0 then lam
  else
    let q := assigned[i - 1]!
    let c := which[q]!
    let x := lam[c]! ^^^ sigLoop t lam (t.deg * q) t.deg 0
    labBack t which assigned (i - 1) (lam.set! c x)

partial def labT (odd lam : Array Nat) (i acc : Nat) : Nat :=
  if i < odd.size then labT odd lam (i + 1) (acc ^^^ lam[odd[i]!]!) else acc

/-- Signatures of the free qubits that are not known to be unavailable (`sigA`, 0 = not taken),
chained by residue mod 4093 (`head`, `next`: qubit + 1, 0 = end). -/
structure LabTab where
  sigA : Array Nat
  head : Array Nat
  next : Array Nat
  deriving Inhabited

partial def labFill (t : TU) (stt : St) (lam queried : Array Nat) (cached : Array Bool) (q : Nat)
    (sigA head next : Array Nat) : LabTab :=
  if q < t.cx.n then
    if rd stt q == 0 && !(queried[q]! == t.mark && !cached[q]!) then
      let s := sigLoop t lam (t.deg * q) t.deg 0
      if s != 0 then
        let b := s % 4093
        let h := head[b]!
        labFill t stt lam queried cached (q + 1) (sigA.set! q s) (head.set! b (q + 1)) (next.set! q h)
      else labFill t stt lam queried cached (q + 1) sigA head next
    else labFill t stt lam queried cached (q + 1) sigA head next
  else { sigA := sigA, head := head, next := next }

/-- First member (qubit + 1) of the chain from `x` that the trusted test would count against the
value `v`: any member (test by residues), or one with signature `v` (exact test).  0: none. -/
partial def labFind (exact : Bool) (sigA next : Array Nat) (v x : Nat) : Nat :=
  if x == 0 then 0
  else
    let s := sigA[x - 1]!
    if s != 0 && (!exact || s == v) then x else labFind exact sigA next v next[x - 1]!

/-- First qubit from `q` on whose signature plus `T` is counted as a signature. -/
partial def labPairScan (exact : Bool) (sigA head next : Array Nat) (T q n : Nat) : Nat :=
  if q < n then
    let s := sigA[q]!
    if s != 0 && labFind exact sigA next (s ^^^ T) head[(s ^^^ T) % 4093]! != 0 then q
    else labPairScan exact sigA head next T (q + 1) n
  else n

structure LabRes where
  ok : Bool
  coll : Bool             -- failed only because two different signatures have the same residue
  queried : Array Nat
  cached : Array Bool
  unav : List (Nat × Wit)
  deriving Inhabited

/-- The oracle's copy of the trusted label test at outside budget `e` for the labels `lam`
(`T` = sum over the odd checks).  A free qubit that stands in the way is examined: if it is not
available it is recorded with its witness (the trusted side then does not count it). -/
def TU.labelTest (t : TU) (stt : St) (lam : Array Nat) (T e : Nat) (queried0 : Array Nat)
    (cached0 : Array Bool) (unav0 : List (Nat × Wit)) : LabRes := Id.run do
  let n := t.cx.n
  let tab := labFill t stt lam queried0 cached0 0 (Array.replicate n 0) (Array.replicate 4093 0)
    (Array.replicate n 0)
  let head := tab.head
  let next := tab.next
  let mut sigA := tab.sigA
  let mut queried := queried0
  let mut cached := cached0
  let mut unav := unav0
  let mut ok := true
  let mut coll := false
  -- no free qubit with signature T
  for _ in [0:n + 1] do
    let x := labFind t.lexact sigA next T head[T % 4093]!
    if x == 0 then break
    let q := x - 1
    if queried[q]! == t.mark then
      ok := false
      coll := sigA[q]! != T
      break
    queried := queried.set! q t.mark
    match t.availWit q with
    | some w =>
      cached := cached.set! q false
      unav := (q, w) :: unav
      sigA := sigA.set! q 0
    | none =>
      cached := cached.set! q true
      ok := false
      coll := sigA[q]! != T
      break
  -- no two free qubits whose signatures add up to T
  if ok && e == 2 then
    let mut q := 0
    for _ in [0:4 * n + 4] do
      q := labPairScan t.lexact sigA head next T q n
      if q ≥ n then break
      let known := queried[q]! == t.mark
      let wq := if known then none else t.availWit q
      if !known then queried := queried.set! q t.mark
      match wq with
      | some w =>
        cached := cached.set! q false
        unav := (q, w) :: unav
        sigA := sigA.set! q 0
      | none =>
        if !known then cached := cached.set! q true
        let v := sigA[q]! ^^^ T
        let x := labFind t.lexact sigA next v head[v % 4093]!
        let q2 := x - 1
        if x == 0 then
          q := q + 1
        else if q2 == q || queried[q2]! == t.mark then
          ok := false
          coll := sigA[q2]! != v
          break
        else
          queried := queried.set! q2 t.mark
          match t.availWit q2 with
          | some w =>
            cached := cached.set! q2 false
            unav := (q2, w) :: unav
            sigA := sigA.set! q2 0
          | none =>
            cached := cached.set! q2 true
            ok := false
            coll := sigA[q2]! != v
            break
  return { ok := ok, coll := coll, queried := queried, cached := cached, unav := unav }

/-- Number of candidates of the odd check `c` that survive the child-budget rule of the trusted
part (`budgetCut`) when `lb` cuts with charges `dirty` are packed. -/
partial def surviveJ (t : TU) (dirty : Array Nat) (b k acc : Nat) : Nat :=
  if k == 0 then acc
  else
    let p := t.ports[b + k - 1]!
    surviveJ t dirty b (k - 1)
      (if t.idx[p / 16]! == 0 && (dirty[p / 16]! &&& (65535 ^^^ bitN (p % 16))) == 0 then acc + 1 else acc)

partial def surviveLoop (t : TU) (stt : St) (dirty queried : Array Nat) (cached : Array Bool)
    (row : Array Nat) (lb left j acc : Nat) : Nat :=
  if j < t.w then
    let q := row[j]!
    if rd stt q == 0 && queried[q]! == t.mark && cached[q]! then
      let b := t.deg * q
      let p0 := t.ports[b]!
      let ch := (dirty[p0 / 16]! >>> (p0 % 16)) &&& 1
      let jn := surviveJ t dirty b t.deg 0
      surviveLoop t stt dirty queried cached row lb left (j + 1)
        (if left ≤ (lb - ch) + jn then acc else acc + 1)
    else surviveLoop t stt dirty queried cached row lb left (j + 1) acc
  else acc

/-- Index of the odd check with the fewest charged qubits among those not yet tried. -/
partial def pickMin (odd dirty : Array Nat) (tried : Array Bool) (i best bestV : Nat) : Nat :=
  if i < odd.size then
    if tried[i]! then pickMin odd dirty tried (i + 1) best bestV
    else
      let v := popcN (dirty[odd[i]!]!)
      if v < bestV then pickMin odd dirty tried (i + 1) i v else pickMin odd dirty tried (i + 1) best bestV
  else best

structure BoundRes where
  lb : Nat
  pivot : Nat
  dead : Bool
  cuts : Array (List Nat)
  unav : List (Nat × Wit)
  n1 : Nat
  nN : Nat
  nRows : Nat
  nP : Nat
  pRows : Nat
  labels : Array Nat
  deriving Inhabited

/-- `bound`: odd checks without charged qubit, then cleaned odd checks, then peeling cuts; every
cut is recorded.  The large record `t` is only read here; the arrays that change are local
variables. -/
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
  let mut nP := 0
  let mut pRows := 0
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
    let value := if t.pivotRule == 0 then avail * 8 + common else avail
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
    let md := t.maxDepth
    for dd in [0:md] do
      let depth := dd + 1
      if t.brk == 0 && lb + nodd * (md - depth + 1) ≤ left then break
      let mut tried : Array Bool := if t.cord == 0 then #[] else Array.replicate nodd false
      for i0 in [0:nodd] do
        -- `cord = 1`: the odd check with the fewest charged qubits among those not yet tried
        let ii := if t.cord == 0 then i0 else pickMin t.odd dirty tried 0 nodd 999
        if t.cord != 0 then tried := tried.set! ii true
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
      if t.brk == 1 && lb + nodd * (md - depth) ≤ left then break
  let mut labels : Array Nat := #[]
  if !stop && t.gap != 0 && left < lb + t.gap then
    let nq1 := t.cx.n + 1
    let mut which : Array Nat := Array.replicate t.cx.n 0
    let mut queue : Array Nat := Array.mkEmpty 256
    let mut confl : Array Nat := Array.mkEmpty 64
    let mut sup : St := t.zero
    for _ in [0:left + 2] do
      if lb > left then break
      let e := left - lb
      let useLab := t.lab != 0 && decide (1 ≤ e) && decide (e ≤ t.lab)
      let lg := peelLog t.mc t.mc dirty (queue.shrink 0)
      dirty := lg.1
      -- with the label test the propagation runs to the end (the labels need all of it)
      let ps := peelRun t nq1 (if useLab then 1000000000 else 1) 0 0 0 0 (peelOdd t.odd 0 dirty) lg.2
        which (Array.mkEmpty 64) (confl.shrink 0)
      if useLab && !ps.confl.isEmpty then
        for k in [0:t.ltries] do
          let lam := labBack t ps.which ps.assigned ps.assigned.size
            (labInit t ps.live (k * t.mc) 0 (Array.mkEmpty t.mc))
          let tt := labT t.odd lam 0 0
          if tt == 0 then break
          let lr := t.labelTest stt lam tt e queried cached unav
          queried := lr.queried
          cached := lr.cached
          unav := lr.unav
          if lr.ok then
            labels := lam
            break
          if !lr.coll then break
      if !labels.isEmpty then break
      let mut got := false
      let nc := if useLab then min 1 ps.confl.size else ps.confl.size
      for ci in [0:nc] do
        if lb > left then break
        let code := ps.confl[ci]!
        let r := code / nq1
        let bk := peelBack t ps.which ps.assigned (code % nq1) (togRow t.rowsA[r]! 0 sup)
          ((Array.mkEmpty 16).push r)
        let rows := bk.2
        sup := bk.1
        if peelValid t dirty rows 0 0 sup then
          for rr in rows do
            let h := allocRow t stt rr dirty queried cached unav
            dirty := h.dirty
            queried := h.queried
            cached := h.cached
            unav := h.unav
          let ws := peelWeight t stt queried cached rows 0 0 0 sup
          sup := ws.2
          nP := nP + 1
          pRows := pRows + rows.size
          got := true
          if ws.1 == 0 then
            -- an odd sum of checks without free qubit: the same cut may be repeated
            for _ in [0:left + 1 - lb] do
              cuts := cuts.push rows.toList
            lb := left + 1
          else
            cuts := cuts.push rows.toList
            lb := lb + 1
        else
          sup := peelClear t rows 0 0 sup
      which := ps.which
      queue := ps.queue
      confl := ps.confl
      if !got then break
    if lb > left then stop := true
  if !stop && labels.isEmpty && t.pivotRule == 2 then
    let mut bestS := 999
    for ii in [0:nodd] do
      let c := t.odd[ii]!
      let sv := surviveLoop t stt dirty queried cached t.rowsA[c]! lb left 0 0
      if sv < bestS then
        bestS := sv
        pivot := c
  let res : BoundRes :=
    { lb := if dead then left + 1 else lb, pivot := pivot, dead := dead,
      cuts := if dead then #[] else cuts, unav := unav, n1 := n1, nN := nN, nRows := nRows,
      nP := nP, pRows := pRows, labels := if dead || lb > left then #[] else labels }
  return (res, { t with queried := queried, cached := cached, fail := fail })

/-- The plan at the current node (`grow` of the solver up to the choice of the pivot). -/
def TU.plan (t : TU) (stt : St) (left : Nat) : Plan × TU :=
  if t.rootViol != 0 then ({ kind := 1, aux := t.rootViol - 1 }, t)
  else if t.poison then ({ kind := 4 }, t)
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
    else if t.odd.size > t.deg * left then
      ({ kind := 2, list := sortNat ((t.odd.extract 0 (t.deg * left + 1)).toList) },
        { t with st := { t.st with oddPrune := t.st.oddPrune + 1 } })
    else
      let kc := if t.classOK then
          (List.range t.cl.size).foldl (fun acc k => if t.cl[k]! > left then k + 1 else acc) 0
        else 0
      if kc != 0 then
        let k := kc - 1
        let rs := (t.odd.toList.filter (fun c => c / t.cls == k)).take (left + 1)
        ({ kind := 3, pivot := rs.headD 0, cuts := rs.map (fun c => [c]) },
          { t with st := { t.st with classPrune := t.st.classPrune + 1 } })
      else
        let bt := t.bound stt left
        let br := bt.1
        let t := bt.2
        let st := t.st
        let st := { st with unav := st.unav + br.unav.length, cuts1 := st.cuts1 + br.n1,
                            cutsN := st.cutsN + br.nN, cutRows := st.cutRows + br.nRows,
                            cutsP := st.cutsP + br.nP, peelRows := st.peelRows + br.pRows }
        let st :=
          if br.dead then { st with dead := st.dead + 1 }
          else if br.lb > left then { st with cutPrune := st.cutPrune + 1 }
          else if !br.labels.isEmpty then st
          else { st with branch := st.branch + 1 }
        let row := t.cx.row br.pivot
        let pref :=
          if !t.guide.isEmpty then row.filter (fun x => t.guide.getD x false)
          else if t.order == 0 || br.lb > left || !br.labels.isEmpty then []
          else
            let key : Nat → Nat := fun x => commonOf t br.pivot x
            let ks := List.range (t.deg + 1)
            let ks := if t.order == 1 then ks.reverse else ks
            ks.flatMap (fun k => row.filter (fun x => key x == k))
        -- a node closed by labels is counted in no other counter (nodes minus the others)
        ({ kind := 3, pivot := br.pivot, cuts := br.cuts.toList, unav := br.unav, list := pref,
           labels := br.labels },
          { t with st := st, labelPend := !br.labels.isEmpty })

def TU.load (t : TU) (root : List Nat) : TU := Id.run do
  let g := if t.W < 63 then root.length else 0
  let mut t := { t with seedG := g, rootViol := 0 }
  for q in root do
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
      cutsP := x.cutsP + y.cutsP, peelRows := x.peelRows + y.peelRows,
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
operator of weight at most `W` (see `check07_sound`). -/
def checkJob (f : CodeFile) (W D : Nat) (sec : Sec) (j : Nat) : Bool :=
  checkPartB f W D sec j 0 1 0 0

end QEDVerify.Check07
