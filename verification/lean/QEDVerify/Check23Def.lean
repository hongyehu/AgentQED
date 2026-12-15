/-
Verified checker for code23: a DPLL search over the qubits, the method of the harness's
generic reference engine `solver/aitools/src/qd_exact.cpp`, made verifiable.

Everything the executable `check23` runs is defined here.  This file imports Lean core only
(never Mathlib), so that it compiles to native code.  The soundness theorem
`QEDVerify.Check23.check23_sound` (file `Check23Sound.lean`) is about these very definitions.

## The search (one sector: syndrome rows `R`, stabilizer rows `S`)

A state gives every qubit a value in a byte array `st`: `1` = IN, `2` = OUT, anything else =
FREE.  `w` counts the IN qubits.  The search follows a logical operator `U` of least weight
with `wt U ≤ W`; a state is *consistent* with `U` if IN ⊆ U and OUT ∩ U = ∅.

* **Unit propagation** (`prop`).  For a row `c` the checker computes, from `st` itself, the
  parity of the IN qubits on `c`, the number of FREE qubits on `c` and the first of them
  (`scan`).  Odd with no FREE qubit: conflict.  Odd with one FREE qubit: it is forced IN (and if
  `w ≥ W` already: conflict).  Even with one FREE qubit: it is forced OUT.
* **Bounds** (`bound`).  Every odd row contains a FREE qubit of `U`.  (a) `w ≥ W` and one odd
  row: prune.  (b) `u` distinct odd rows, every qubit on at most `maxcol` rows (tested by
  `colsOK`): `U` has at least `u / maxcol` more qubits.  (c) packing: odd rows with pairwise
  disjoint FREE sets each need their own further qubit of `U`.
* **Leaf** (`leafOK`).  If all rows are even, the IN set (nonempty) has zero syndrome and lies
  inside `U`; a least-weight logical has no such proper subset, so IN = U.  The IN set is then
  shown to be a sum of stabilizer rows (an untrusted elimination `certOf` names the rows, the
  checker XORs them and compares); then `U` would be a stabilizer — impossible.  A leaf that
  cannot be certified makes the job return `false`.
* **Branching** on a FREE qubit `q` (heuristic choice): IN | OUT.
* **Roots.**  Job root `r`: all qubits `< r` OUT, `r` IN ("the smallest qubit of `U` is `r`").
* **Jobs.**  Job `j` = root `j / 2^D` and the first `D` branch decisions given by the bits of
  `j % 2^D` (`bitsOf`); `numJobs = n · 2^D`.

All choices (which rows to propagate, which row to branch on, the order of the packing, the
qubit to branch on) are taken from bookkeeping arrays (`Hint`) that copy the engine's
incremental data structures exactly (so that node counts can be compared with `qd_exact`);
nothing about the hints is used in the proof: every action is re-verified on `st`.

Nothing about the code is assumed: `checkInput` tests every fact the proof uses.
-/
import Lean.Data.Json

namespace QEDVerify.Check23

/-! ## Input -/

/-- The part of an input file that defines the code. -/
structure CodeFile where
  n : Nat
  hx : List (List Nat)
  hz : List (List Nat)

/-- Parse `{"n": …, "hx": [[…], …], "hz": [[…], …], …}` with Lean's JSON parser. -/
def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? Nat "n"
  let hx ← j.getObjValAs? (List (List Nat)) "hx"
  let hz ← j.getObjValAs? (List (List Nat)) "hz"
  pure ⟨n, hx, hz⟩

/-- The sector that is searched.  `Z`: operators with zero `hx`-syndrome modulo the span of
`hz`.  `X`: zero `hz`-syndrome modulo the span of `hx`. -/
inductive Sec where
  | Z
  | X
  deriving DecidableEq, Repr

/-- The syndrome rows of a sector. -/
def hRows (f : CodeFile) : Sec → List (List Nat)
  | .Z => f.hx
  | .X => f.hz

/-- The stabilizer rows of a sector. -/
def sRows (f : CodeFile) : Sec → List (List Nat)
  | .Z => f.hz
  | .X => f.hx

/-- A row has no repeated entry. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: r => !r.contains x && nodupB r

/-- Every row is free of repetitions and inside the range. -/
def rowsOK (n : Nat) (R : List (List Nat)) : Bool :=
  R.all fun r => nodupB r && r.all fun q => decide (q < n)

/-- The two families of rows commute, and no row repeats a qubit or leaves the range. -/
def commOK (f : CodeFile) : Bool :=
  rowsOK f.n f.hx && rowsOK f.n f.hz &&
  f.hx.all fun r => f.hz.all fun r' => (r.countP fun q => r'.contains q) % 2 == 0

/-! ## Masks -/

/-- The mask with the bits of a list of positions. -/
def maskOf (l : List Nat) : Nat := l.foldl (fun a q => a ||| (1 <<< q)) 0

/-- XOR of the masks named by a list of indices (index out of range: `0`). -/
def xorL (sm : Array Nat) : List Nat → Nat
  | [] => 0
  | i :: l => sm.getD i 0 ^^^ xorL sm l

/-! ## Tables -/

/-- The tables of a sector. -/
structure Tab where
  n : Nat
  m : Nat
  /-- syndrome rows -/
  rows : Array (List Nat)
  /-- for every qubit, the rows containing it (built here, tested by `colsOK`) -/
  cols : Array (List Nat)
  maxcol : Nat
  /-- masks of the stabilizer rows -/
  smask : Array Nat
  /-- untrusted: echelon basis of the stabilizer rows by leading bit, with the combination -/
  piv : Array (Nat × Nat)

/-- For every qubit the rows that contain it, in increasing order. -/
def mkCols (n : Nat) (rows : Array (List Nat)) : Array (List Nat) := Id.run do
  let mut col : Array (Array Nat) := Array.replicate n #[]
  let mut c := 0
  for r in rows do
    for q in r do
      col := col.modify q (fun a => a.push c)
    c := c + 1
  return col.map (·.toList)

/-- Reduce `x` (with combination `cb`) by the pivots; `fuel` bounds the steps. -/
def reducePiv (piv : Array (Nat × Nat)) : Nat → Nat → Nat → Nat × Nat
  | 0, x, cb => (x, cb)
  | fuel + 1, x, cb =>
    if x == 0 then (x, cb)
    else
      let p := piv.getD x.log2 (0, 0)
      if p.1 == 0 then (x, cb) else reducePiv piv fuel (x ^^^ p.1) (cb ^^^ p.2)

/-- Untrusted: echelon basis of the stabilizer masks with the combinations that produce them. -/
def mkPiv (n : Nat) (sm : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut piv : Array (Nat × Nat) := Array.replicate n (0, 0)
  let mut i := 0
  for x in sm do
    let (y, cb) := reducePiv piv (n + 1) x (1 <<< i)
    if y != 0 then
      piv := piv.set! y.log2 (y, cb)
    i := i + 1
  return piv

def mkTab (f : CodeFile) (sec : Sec) : Tab :=
  let rows := (hRows f sec).toArray
  let cols := mkCols f.n rows
  let maxcol := cols.foldl (fun a l => max a l.length) 1
  let smask := (sRows f sec).toArray.map maskOf
  { n := f.n, m := rows.size, rows := rows, cols := cols, maxcol := maxcol, smask := smask
    piv := mkPiv f.n smask }

/-- `cols` lists, for every row `c` and qubit `q` of it, the row `c` among the rows of `q`; and
no qubit has more than `maxcol` rows listed. -/
def colsOK (T : Tab) : Bool :=
  (List.range T.m).all (fun c => (T.rows.getD c []).all fun q => (T.cols.getD q []).contains c) &&
  T.cols.all fun l => decide (l.length ≤ T.maxcol)

/-- The input test. -/
def checkInput (f : CodeFile) (sec : Sec) : Bool :=
  commOK f && colsOK (mkTab f sec)

/-! ## The state -/

/-- Value of qubit `i` (0 beyond the end). -/
@[inline] def rd (a : ByteArray) (i : Nat) : UInt8 :=
  if h : i < a.size then a.get i h else 0

/-- FREE: neither IN (1) nor OUT (2). -/
@[inline] def isFree (st : ByteArray) (q : Nat) : Bool := rd st q != 1 && rd st q != 2

/-- Result of scanning a row: parity of IN qubits, number of FREE qubits, the first FREE. -/
structure Scan where
  par : Bool
  nfree : Nat
  ff : Nat

def scanGo (st : ByteArray) : List Nat → Bool → Nat → Nat → Scan
  | [], p, k, x => ⟨p, k, x⟩
  | q :: l, p, k, x =>
    let s := rd st q
    if s == 1 then scanGo st l (!p) k x
    else if s == 2 then scanGo st l p k x
    else if k == 0 then scanGo st l p 1 q
    else scanGo st l p (k + 1) x

def scan (st : ByteArray) (l : List Nat) : Scan := scanGo st l false 0 0

/-! ## Bookkeeping (untrusted: decides only which verified action is tried) -/

structure Hint where
  par : ByteArray
  nfree : ByteArray
  ulist : Array Nat
  /-- position + 1 in `ulist`; 0 = absent -/
  upos : Array Nat
  /-- `2 q + 1` for IN, `2 q` for OUT -/
  trail : Array Nat
  queue : Array Nat
  marks : ByteArray
  stamp : UInt8
  nodes : Nat
  leaves : Nat
  pr0 : Nat
  pr1 : Nat
  pr2 : Nat
  bad : Nat

def setUnsat (c : Nat) (on : Bool) (h : Hint) : Hint :=
  if on then
    let sz := h.ulist.size
    { h with upos := h.upos.set! c (sz + 1), ulist := h.ulist.push c }
  else
    let p := h.upos.getD c 1 - 1
    let last := h.ulist.back!
    let ul := (h.ulist.set! p last).pop
    let up := (h.upos.set! last (p + 1)).set! c 0
    { h with ulist := ul, upos := up }

def hInRow (h : Hint) (c : Nat) : Hint :=
  let p := h.par.get! c ^^^ 1
  let f := h.nfree.get! c - 1
  let h := { h with par := h.par.set! c p, nfree := h.nfree.set! c f }
  let h := setUnsat c (p == 1) h
  { h with queue := h.queue.push c }

def hOutRow (h : Hint) (c : Nat) : Hint :=
  let f := h.nfree.get! c - 1
  { h with nfree := h.nfree.set! c f, queue := h.queue.push c }

/-- Bookkeeping of `assign_in q`. -/
def hIn (T : Tab) (q : Nat) (h : Hint) : Hint :=
  (T.cols.getD q []).foldl hInRow { h with trail := h.trail.push (2 * q + 1) }

/-- Bookkeeping of `assign_out q`. -/
def hOut (T : Tab) (q : Nat) (h : Hint) : Hint :=
  (T.cols.getD q []).foldl hOutRow { h with trail := h.trail.push (2 * q) }

def unInRow (h : Hint) (c : Nat) : Hint :=
  let p := h.par.get! c ^^^ 1
  let f := h.nfree.get! c + 1
  let h := { h with par := h.par.set! c p, nfree := h.nfree.set! c f }
  setUnsat c (p == 1) h

def unOutRow (h : Hint) (c : Nat) : Hint :=
  let f := h.nfree.get! c + 1
  { h with nfree := h.nfree.set! c f }

/-- Undo the bookkeeping down to trail length `mark`. -/
def undoGo (T : Tab) (mark : Nat) : Nat → Hint → Hint
  | 0, h => h
  | fuel + 1, h =>
    if h.trail.size ≤ mark then h
    else
      let e := h.trail.back!
      let h := { h with trail := h.trail.pop }
      let q := e / 2
      let h := if e % 2 == 1 then (T.cols.getD q []).foldl unInRow h
        else (T.cols.getD q []).foldl unOutRow h
      undoGo T mark fuel h

def undoTo (T : Tab) (mark : Nat) (h : Hint) : Hint := undoGo T mark h.trail.size h

/-! ## Propagation -/

structure PRes where
  ok : Bool
  st : ByteArray
  w : Nat
  h : Hint

/-- Unit propagation over the rows on the queue.  Every action is decided on `scan st`:
the hint `nfree` only lets rows with two or more FREE qubits be skipped. -/
def prop (T : Tab) (W : Nat) : Nat → ByteArray → Nat → Hint → PRes
  | 0, st, w, h => ⟨true, st, w, h⟩
  | fuel + 1, st, w, h =>
    if h.queue.isEmpty then ⟨true, st, w, h⟩
    else
      let c := h.queue.back!
      let h := { h with queue := h.queue.pop }
      if 2 ≤ (h.nfree.get! c).toNat then prop T W fuel st w h
      else
        let s := scan st (T.rows.getD c [])
        if s.par then
          if s.nfree == 0 then ⟨false, st, w, { h with queue := #[] }⟩
          else if s.nfree == 1 then
            if W ≤ w then ⟨false, st, w, { h with queue := #[] }⟩
            else prop T W fuel (st.set! s.ff 1) (w + 1) (hIn T s.ff h)
          else prop T W fuel st w h
        else if s.nfree == 1 then prop T W fuel (st.set! s.ff 2) w (hOut T s.ff h)
        else prop T W fuel st w h

/-- Fuel of one propagation (never exhausted in practice; running out only stops early). -/
def propFuel : Nat := 1000000000

/-! ## Bounds -/

/-- Every listed row is odd and the list has no repetition (marks in a fresh array). -/
def oddDist (T : Tab) (st : ByteArray) : List Nat → ByteArray → Bool
  | [], _ => true
  | c :: cs, mk => (scan st (T.rows.getD c [])).par && rd mk c != 1 && oddDist T st cs (mk.set! c 1)

/-- No FREE qubit of `l` carries the mark `stamp`. -/
def disj (st marks : ByteArray) (stamp : UInt8) (l : List Nat) : Bool :=
  l.all fun q => !isFree st q || rd marks q != stamp

/-- Mark the FREE qubits of `l`. -/
def markFree (st : ByteArray) (stamp : UInt8) : List Nat → ByteArray → ByteArray
  | [], mk => mk
  | q :: l, mk => markFree st stamp l (if isFree st q then mk.set! q stamp else mk)

structure PkRes where
  marks : ByteArray
  pruned : Bool
  bad : Bool

/-- The packing bound over the rows in the given order. -/
def pack (T : Tab) (st : ByteArray) (stamp : UInt8) (budget : Nat) :
    List Nat → ByteArray → Nat → PkRes
  | [], mk, _ => ⟨mk, false, false⟩
  | c :: cs, mk, k =>
    let l := T.rows.getD c []
    if !(scan st l).par then ⟨mk, false, true⟩
    else if disj st mk stamp l then
      let mk := markFree st stamp l mk
      if budget < k + 1 then ⟨mk, true, false⟩ else pack T st stamp budget cs mk (k + 1)
    else pack T st stamp budget cs mk k

inductive BRes where
  | prune (kind : Nat)
  | bad
  | branch (c : Nat)

/-- Packing order (rows by hint `nfree`, then position in `ulist`) and the branching row
(smallest index among the rows of least `nfree`). -/
def order (h : Hint) : List Nat × Nat :=
  let ul := h.ulist.toList
  let nf := fun c => (h.nfree.get! c).toNat
  let lo := ul.foldl (fun a c => min a (nf c)) 255
  let hi := ul.foldl (fun a c => max a (nf c)) 0
  let br := ul.foldl (fun a c => if nf c == lo && c < a then c else a) (ul.headD 0 + 1000000000)
  ((List.range (hi + 1 - lo)).flatMap fun d => ul.filter fun c => nf c == lo + d, br)

def bound (T : Tab) (W : Nat) (st : ByteArray) (w : Nat) (h : Hint) : BRes × Hint :=
  if W ≤ w then
    if (scan st (T.rows.getD (h.ulist.getD 0 0) [])).par then (.prune 0, h) else (.bad, h)
  else
    let budget := W - w
    if budget * T.maxcol < h.ulist.size then
      if oddDist T st h.ulist.toList (ByteArray.mk (Array.replicate T.m 0)) then (.prune 1, h)
      else (.bad, h)
    else
      let stamp : UInt8 := if h.stamp == 255 then 1 else h.stamp + 1
      let mk0 := if h.stamp == 255 then ByteArray.mk (Array.replicate T.n 0) else h.marks
      let mk0 := if mk0.size == T.n then mk0 else ByteArray.mk (Array.replicate T.n 0)
      let (ord, br) := order h
      let h := { h with marks := ByteArray.empty, stamp := stamp }
      let r := pack T st stamp budget ord mk0 0
      let h := { h with marks := r.marks }
      if r.bad then (.bad, h) else if r.pruned then (.prune 2, h) else (.branch br, h)

/-- Branch qubit: the FREE qubit of row `c` on the most odd rows (first on ties). -/
def pick (T : Tab) (st : ByteArray) (h : Hint) (c : Nat) : Nat :=
  ((T.rows.getD c []).foldl (fun (acc : Nat × Nat) q =>
    if !isFree st q then acc
    else
      let sc := (T.cols.getD q []).foldl (fun a c' => a + (h.par.get! c').toNat) 0
      if acc.2 < sc + 1 then (q, sc + 1) else acc) (T.n, 0)).1

/-! ## Leaves -/

/-- Mask of the IN qubits below `k`, OR-ed into `a`. -/
def inMaskGo (st : ByteArray) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => inMaskGo st k (if rd st k == 1 then a ||| (1 <<< k) else a)

def inMask (n : Nat) (st : ByteArray) : Nat := inMaskGo st n 0

/-- The positions of the set bits of `x` below `k`. -/
def bitsList (x : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => if x.testBit k then k :: bitsList x k else bitsList x k

/-- Untrusted: stabilizer rows whose sum is `x`, if the elimination finds them. -/
def certOf (T : Tab) (x : Nat) : List Nat :=
  let (y, cb) := reducePiv T.piv (T.n + 1) x 0
  if y == 0 then bitsList cb T.smask.size else []

/-- A leaf is accepted (pruned) when the IN set is nonempty, has zero syndrome, and is the XOR
of the stabilizer rows named by `certOf`. -/
def leafOK (T : Tab) (st : ByteArray) (w : Nat) : Bool :=
  decide (0 < w) && T.rows.all (fun l => !(scan st l).par) &&
    (let x := inMask T.n st
     xorL T.smask (certOf T x) == x)

/-! ## The search -/

/-- Whether a path lets the IN child be explored (not when it starts with OUT). -/
def takeIn : List Bool → Bool
  | false :: _ => false
  | _ => true

/-- Whether a path lets the OUT child be explored (not when it starts with IN). -/
def takeOut : List Bool → Bool
  | true :: _ => false
  | _ => true

/-- One child: search below the propagated state `pr` (if propagation found no conflict), then
undo the bookkeeping to trail length `t1`.  `rec` is the search with one unit less fuel. -/
def kid (T : Tab) (rec : List Bool → ByteArray → Nat → Hint → Hint × Bool) (path : List Bool)
    (t1 : Nat) (pr : PRes) : Hint × Bool :=
  let r := if pr.ok then rec path.tail pr.st pr.w pr.h else (pr.h, true)
  (undoTo T t1 r.1, r.2)

/-- Search below a state.  `path`: forced branch decisions (`true` = IN child only, `false` =
OUT child only); `[]`: both children.  Returns the bookkeeping and the verdict. -/
def search (T : Tab) (W : Nat) : Nat → List Bool → ByteArray → Nat → Hint → Hint × Bool
  | 0, _, _, _, h => ({ h with bad := h.bad + 1 }, false)
  | fuel + 1, path, st, w, h =>
    let h := { h with nodes := h.nodes + 1 }
    if h.ulist.isEmpty then
      if leafOK T st w then ({ h with leaves := h.leaves + 1 }, true)
      else ({ h with leaves := h.leaves + 1, bad := h.bad + 1 }, false)
    else
      match bound T W st w h with
      | (.prune k, h) =>
        (if k == 0 then { h with pr0 := h.pr0 + 1 } else if k == 1 then { h with pr1 := h.pr1 + 1 }
          else { h with pr2 := h.pr2 + 1 }, true)
      | (.bad, h) => ({ h with bad := h.bad + 1 }, false)
      | (.branch c, h) =>
        let q := pick T st h c
        if !(decide (q < T.n) && isFree st q) then ({ h with bad := h.bad + 1 }, false)
        else
          let t1 := h.trail.size
          let r1 : Hint × Bool :=
            if takeIn path then
              kid T (search T W fuel) path t1 (prop T W propFuel (st.set! q 1) (w + 1) (hIn T q h))
            else (h, true)
          if !r1.2 then r1
          else if takeOut path then
            kid T (search T W fuel) path t1 (prop T W propFuel (st.set! q 2) w (hOut T q r1.1))
          else r1

/-! ## Roots and jobs -/

/-- The state at root `r`: qubits `< r` OUT, `r` IN. -/
def initSt (n r : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun q => if q.val < r then 2 else if q.val = r then 1 else 0⟩

def emptyHint (T : Tab) : Hint :=
  { par := ByteArray.mk (Array.replicate T.m 0)
    nfree := ByteArray.mk (T.rows.map fun l => l.length.toUInt8)
    ulist := #[], upos := Array.replicate T.m 0, trail := #[], queue := #[]
    marks := ByteArray.mk (Array.replicate T.n 0), stamp := 0
    nodes := 0, leaves := 0, pr0 := 0, pr1 := 0, pr2 := 0, bad := 0 }

/-- Bookkeeping at root `r` (the engine's `open_root`). -/
def rootHint (T : Tab) (r : Nat) : Hint :=
  hIn T r ((List.range r).foldl (fun h q => hOut T q h) (emptyHint T))

/-- `d` bits of `x`, least significant first. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, x => (x % 2 == 1) :: bitsOf d (x / 2)

/-- Run job `j` with split depth `D`. -/
def runJob (T : Tab) (W D j : Nat) : Hint × Bool :=
  let r := j / 2 ^ D
  let p := bitsOf D (j % 2 ^ D)
  if W == 0 || T.n ≤ r then (emptyHint T, true)
  else
    let pr := prop T W propFuel (initSt T.n r) 1 (rootHint T r)
    if pr.ok then search T W (T.n + 1) p pr.st pr.w pr.h else (pr.h, true)

/-- Split depth of the jobs. -/
def splitD : Nat := 4

def numJobs (f : CodeFile) (_W : Nat) (_sec : Sec) : Nat := f.n * 2 ^ splitD

def checkJob (f : CodeFile) (W : Nat) (sec : Sec) (j : Nat) : Bool :=
  (runJob (mkTab f sec) W splitD j).2

end QEDVerify.Check23
