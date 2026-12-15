/-
Verified checker for the "slices with a shared budget" search (code8, code9): definitions.

Everything the executable `check08` runs is defined here.  This file imports Lean core only
(never Mathlib), so that it compiles to native code.  The soundness theorem
`QEDVerify.Check08.check08_sound` (file `Check08Sound.lean`) is about these very definitions.

## The search (see `verification/rules/BY_CODE.md` for the method)

The qubits are `M · f + t` with a fibre `f` and a position `t < M`.  The fibres form an
`a × a` array `U` and a `b × b` array `V`; a *slice* is a column of `U` or a row of `V` (for
the X sector: a row of `U` or a column of `V`).  Every row of the syndrome matrix `H` meets one
U-slice and one V-slice; the rows meeting the same pair form a *cell*.  The shape `(M, a, b)` is
not hard-coded: `mkCtx` tries the factorisations `n = M (a² + b²)` and keeps the first one for
which the tables pass `checkCtx`.

A logical operator `x` of weight `≤ W` is searched slice by slice:
* its set of non-empty slices (the *active set*) contains two neighbouring slices or is a single
  slice (`admissible`; a minimum-weight logical on pairwise non-neighbouring slices lies in one
  slice);
* at every state, the next slice to be fixed is the one whose event `(|x_v| + prio v, v)` is
  least; fixing slice `v` with weight `k` therefore gives every other unfixed slice `u` the
  floor `k + prio v - prio u + [u < v]` (`evFloor`), and the largest `k` for which the floors
  still fit into the budget is `capFor`;
* the words of a slice that agree with the known neighbours are listed by branching on an
  unsatisfied row of a known cell (`listing`), with the stop rule
  `⌈popcount(residual) / max column weight⌉ > left` (`stopRule`);
* a slice whose known cell has target zero needs two qubits (`cellFloor`);
* if the cyclic shift `t ↦ t + 1` preserves both row sets (`Ctx.shift`), the root slice has its
  least position at `t = 0` (`rootQs`);
* a complete word is tested against the span of the stabilizer rows (`inSpan`); a word that is
  not shown to be in the span makes the job fail.

Nothing in the tables is trusted: `checkCtx` verifies by direct enumeration every property of
the tables that the soundness proof uses.
-/
import Lean.Data.Json

namespace QEDVerify.Check08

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

/-! ## Bit operations -/

/-- The mask with the bits of a list of positions. -/
def maskOf (l : List Nat) : Nat := l.foldl (fun a q => a ||| (1 <<< q)) 0

/-- Position of the lowest set bit (bit trick; no property of it is used in the proof). -/
def lowBit (x : Nat) : Nat := (x ^^^ (x &&& (x - 1))).log2

/-- A set bit of `x ≠ 0`: the lowest one. -/
def pickBit (x : Nat) : Nat :=
  let t := lowBit x
  if x.testBit t then t else x.log2

/-- Number of set bits, by clearing the top bit at most `fuel` times. -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else popc f (x ^^^ (1 <<< x.log2)) + 1

/-- Lower bound for the number of columns of weight `≤ cw` whose sum is `x`. -/
def cellLB (cw x : Nat) : Nat := (popc 64 x + cw - 1) / cw

/-! ## Tables -/

/-- The tables of one slice.  Local qubits are numbered `0 … nQ - 1`, cells `0 … E - 1`. -/
structure SliceTab where
  /-- number of qubits -/
  nQ : Nat
  /-- number of cells -/
  E : Nat
  /-- number of fibres (used for the priorities only) -/
  F : Nat
  /-- local qubit ↦ qubit number of the file -/
  qs : Array Nat
  /-- `col[l][e]`: the rows of cell `e` that contain local qubit `l`, as a mask -/
  col : Array (Array Nat)
  /-- `inc[e][b]`: the local qubits in row `b` of cell `e` -/
  inc : Array (Array (List Nat))
  /-- `nei[e]`: the other slice of cell `e` -/
  nei : Array Nat
  /-- `rev[e]`: the index of cell `e` in the other slice -/
  rev : Array Nat
  /-- `cw[e]`: a bound for the weight of the columns in cell `e` -/
  cw : Array Nat
  /-- `nz[e]`: no column is zero in cell `e` -/
  nz : Array Bool
  /-- `rows[e][b]`: index (in the list of syndrome rows) of row `b` of cell `e` -/
  rows : Array (Array Nat)
  /-- `0 … nQ - 1` -/
  allq : List Nat
  /-- the empty set of banned qubits -/
  ban0 : Array Bool

def SliceTab.empty : SliceTab :=
  { nQ := 0, E := 0, F := 0, qs := #[], col := #[], inc := #[], nei := #[], rev := #[], cw := #[],
    nz := #[], rows := #[], allq := [], ban0 := #[] }

instance : Inhabited SliceTab := ⟨SliceTab.empty⟩

namespace SliceTab

def q (t : SliceTab) (l : Nat) : Nat := t.qs.getD l 0
def c (t : SliceTab) (l e : Nat) : Nat := (t.col.getD l #[]).getD e 0
def incAt (t : SliceTab) (e b : Nat) : List Nat := (t.inc.getD e #[]).getD b []
def neiAt (t : SliceTab) (e : Nat) : Nat := t.nei.getD e 0
def revAt (t : SliceTab) (e : Nat) : Nat := t.rev.getD e 0
def cwAt (t : SliceTab) (e : Nat) : Nat := t.cw.getD e 1
def nzAt (t : SliceTab) (e : Nat) : Bool := t.nz.getD e false
def rowsAt (t : SliceTab) (e : Nat) : Array Nat := t.rows.getD e #[]
def rowAt (t : SliceTab) (e b : Nat) : Nat := (t.rowsAt e).getD b 0

end SliceTab

/-- All tables of one sector. -/
structure Ctx where
  /-- number of qubits -/
  n : Nat
  /-- cyclic length -/
  M : Nat
  /-- the shift `t ↦ t + 1` is used to normalise the root slice -/
  shift : Bool
  /-- the slices -/
  sl : Array SliceTab
  /-- qubit ↦ slice -/
  slOf : Array Nat
  /-- qubit ↦ local number in its slice -/
  locOf : Array Nat
  /-- for every syndrome row a slice, a cell of it and a position, where the row is listed -/
  rowV : Array Nat
  rowE : Array Nat
  rowB : Array Nat
  /-- `piv[i]`: zero, or an element of the stabilizer span with top bit `i` -/
  piv : Array Nat
  /-- `pcomb[i]`: the set of stabilizer rows whose sum is `piv[i]`, as a mask -/
  pcomb : Array Nat

namespace Ctx

def NS (c : Ctx) : Nat := c.sl.size
def tab (c : Ctx) (v : Nat) : SliceTab := c.sl.getD v SliceTab.empty
def slAt (c : Ctx) (g : Nat) : Nat := c.slOf.getD g 0
def locAt (c : Ctx) (g : Nat) : Nat := c.locOf.getD g 0

end Ctx

/-! ## Statistics

The search functions thread a record of counters.  `bad` counts the complete zero-syndrome
words that were not shown to lie in the stabilizer span, plus the calls that ran out of fuel;
a job is accepted iff `bad = 0`. -/

structure Stats where
  bad : Nat := 0
  /-- search states (calls of `search`) -/
  nodes : Nat := 0
  /-- calls of `listing` -/
  locals : Nat := 0
  /-- complete words found in the stabilizer span -/
  leaves : Nat := 0
  /-- slice words rejected by the weight window -/
  rejWt : Nat := 0
  /-- slice words rejected because a known cell disagrees -/
  rejMis : Nat := 0
  /-- slice words rejected because the floors exceed the budget -/
  rejNeed : Nat := 0

namespace Stats

def tick (s : Stats) : Stats := { s with locals := s.locals + 1 }
def node (s : Stats) : Stats := { s with nodes := s.nodes + 1 }
def fail (s : Stats) : Stats := { s with bad := s.bad + 1 }
def leafOk (s : Stats) : Stats := { s with leaves := s.leaves + 1 }
def rejectWt (s : Stats) : Stats := { s with rejWt := s.rejWt + 1 }
def rejectMis (s : Stats) : Stats := { s with rejMis := s.rejMis + 1 }
def rejectNeed (s : Stats) : Stats := { s with rejNeed := s.rejNeed + 1 }

end Stats

/-! ## Listing the words of one slice -/

/-- A set of banned local qubits: all numbers below `thr`, and those marked in `arr`. -/
structure Ban where
  thr : Nat
  arr : Array Bool

def Ban.mem (b : Ban) (q : Nat) : Bool := decide (q < b.thr) || b.arr.getD q false
def Ban.ins (b : Ban) (q : Nat) : Ban := { b with arr := b.arr.setIfInBounds q true }

/-- Cellwise sum of two syndromes with `E` cells. -/
def xorSig (E : Nat) (sig cl : Array Nat) : Array Nat :=
  Array.ofFn (n := E) fun e => sig.getD e.val 0 ^^^ cl.getD e.val 0

/-- Stop rule: some known cell needs more than `left` further columns. -/
def stopRule (t : SliceTab) (K : List Nat) (sig : Array Nat) (left : Nat) : Bool :=
  K.any fun e => decide (left < cellLB (t.cwAt e) (sig.getD e 0))

/-- The first known cell whose residual is not zero. -/
def firstOdd (K : List Nat) (sig : Array Nat) : Option Nat :=
  K.find? fun e => sig.getD e 0 != 0

/-- Try the candidates in order; a candidate that was tried is banned for the later ones. -/
def branch {α : Type} (f : Nat → Ban → α → α) : List Nat → Ban → α → α
  | [], _, a => a
  | q :: qs, ban, a =>
    if ban.mem q then branch f qs ban a
    else
      let ban' := ban.ins q
      branch f qs ban' (f q ban' a)

/-- `listing t K emit tick left sig w ban a` calls `emit (T ++ w)` (up to the order of the
entries) for every set `T` of at most `left` unbanned local qubits such that `sig + σ(T)`
vanishes on the known cells `K`.  `sig` is the residual syndrome, `w` the partial word. -/
def listing {α : Type} (t : SliceTab) (K : List Nat) (emit : List Nat → α → α) (tick : α → α) :
    Nat → Array Nat → List Nat → Ban → α → α
  | 0, sig, w, _, a =>
    if stopRule t K sig 0 then tick a else emit w (tick a)
  | left + 1, sig, w, ban, a =>
    if stopRule t K sig (left + 1) then tick a
    else
      match firstOdd K sig with
      | some e =>
        branch
          (fun q ban' a' =>
            listing t K emit tick left (xorSig t.E sig (t.col.getD q #[])) (q :: w) ban' a')
          (t.incAt e (pickBit (sig.getD e 0))) ban (tick a)
      | none =>
        branch
          (fun q ban' a' =>
            listing t K emit tick left (xorSig t.E sig (t.col.getD q #[])) (q :: w) ban' a')
          t.allq ban (emit w (tick a))

/-! ## Search states -/

/-- An unfixed slice: its number, the floor for its weight, its priority. -/
structure UEnt where
  id : Nat
  lo : Nat
  prio : Int

/-- A search state: the unfixed slices; the syndromes of the words of the fixed slices (the
slices that occur neither in `unf` nor in `syn` are empty); the weight spent; the union of the
fixed words as a mask over the qubits. -/
structure State where
  unf : List UEnt
  syn : List (Nat × Array Nat)
  spent : Nat
  acc : Nat

def isUnf (unf : List UEnt) (u : Nat) : Bool := unf.any fun e => e.id == u

def lookupSyn : List (Nat × Array Nat) → Nat → Array Nat
  | [], _ => #[]
  | (k, a) :: r, v => if k = v then a else lookupSyn r v

/-- The cells of slice `u` whose other slice is fixed. -/
def knownCells (c : Ctx) (unf : List UEnt) (u : Nat) : List Nat :=
  (List.range (c.tab u).E).filter fun e => !isUnf unf ((c.tab u).neiAt e)

/-- The syndrome that the other slice of cell `e` of slice `u` contributes (if it is fixed). -/
def tgtAt (c : Ctx) (syn : List (Nat × Array Nat)) (u e : Nat) : Nat :=
  (lookupSyn syn ((c.tab u).neiAt e)).getD ((c.tab u).revAt e) 0

/-- The targets of slice `u`: `tgtAt` on the known cells, zero elsewhere. -/
def targetArr (c : Ctx) (s : State) (u : Nat) : Array Nat :=
  Array.ofFn (n := (c.tab u).E) fun e =>
    if isUnf s.unf ((c.tab u).neiAt e.val) then 0 else tgtAt c s.syn u e.val

/-- Floor for a non-empty slice word with syndrome `x` in cell `e`. -/
def cellFloor (t : SliceTab) (e x : Nat) : Nat :=
  if x = 0 then (if t.nzAt e then 2 else 1) else cellLB (t.cwAt e) x

/-- Floor for the weight of the non-empty slice `u` from its known cells. -/
def slFloor (c : Ctx) (unf : List UEnt) (syn : List (Nat × Array Nat)) (u : Nat) : Nat :=
  (knownCells c unf u).foldl (fun m e => max m (cellFloor (c.tab u) e (tgtAt c syn u e))) 1

/-- Priority of slice `u`: slices with more known cells are fixed earlier. -/
def prioOf (c : Ctx) (unf : List UEnt) (u : Nat) : Int :=
  let k := (knownCells c unf u).length
  if (c.tab u).F ≤ k then -1000 else if k = 0 then 30 else -4 * (k : Int)

/-- If slice `v` (priority `pv`) is the next slice and has weight `wt`, slice `u` (priority
`pu`) has at least this weight. -/
def evFloor (wt : Nat) (pv pu : Int) (u v : Nat) : Nat :=
  ((wt : Int) + pv - pu + (if u < v then 1 else 0)).toNat

/-- Sum of the floors of the other unfixed slices if slice `ev` is next with weight `k`. -/
def needOthers (ev : UEnt) (k : Nat) : List UEnt → Nat
  | [] => 0
  | eu :: r =>
    (if eu.id = ev.id then 0 else max eu.lo (evFloor k ev.prio eu.prio eu.id ev.id))
      + needOthers ev k r

/-- Slice `ev` can be next with weight `k` within the budget `W`. -/
def feas (W : Nat) (s : State) (ev : UEnt) (k : Nat) : Bool :=
  decide (s.spent + k + needOthers ev k s.unf ≤ W)

def capScan (W : Nat) (s : State) (ev : UEnt) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if feas W s ev (k + 1) then capScan W s ev fuel (k + 1) else k

/-- The largest weight with which slice `ev` can be the next slice (0 if there is none). -/
def capFor (W : Nat) (s : State) (ev : UEnt) : Nat := capScan W s ev W 0

/-- The syndrome of a slice word, cell by cell. -/
def sigOf (t : SliceTab) (L : List Nat) : Array Nat :=
  Array.ofFn (n := t.E) fun e => L.foldl (fun a l => a ^^^ t.c l e.val) 0

/-- The qubits of a slice word as a mask over all qubits. -/
def bitsOf (t : SliceTab) (L : List Nat) : Nat := L.foldl (fun a l => a ||| (1 <<< t.q l)) 0

/-- The unfixed slices after slice `ev` received a word of weight `wt`. -/
def nextUnf (c : Ctx) (unf : List UEnt) (syn' : List (Nat × Array Nat)) (ev : UEnt) (wt : Nat) :
    List UEnt :=
  let rest := unf.filter fun eu => eu.id != ev.id
  rest.map fun eu =>
    { id := eu.id
      lo := max (max eu.lo (evFloor wt ev.prio eu.prio eu.id ev.id)) (slFloor c rest syn' eu.id)
      prio := prioOf c rest eu.id }

def sumLo : List UEnt → Nat
  | [] => 0
  | e :: r => e.lo + sumLo r

/-- Give slice `ev` the word `L` and continue with `k`, unless the word is rejected. -/
def accept (c : Ctx) (W : Nat) (k : State → Stats → Stats) (s : State) (ev : UEnt)
    (L : List Nat) (st : Stats) : Stats :=
  let t := c.tab ev.id
  let wt := L.length
  if wt < ev.lo || W < s.spent + wt then st.rejectWt
  else
    let sig := sigOf t L
    if (knownCells c s.unf ev.id).all fun e => sig.getD e 0 == tgtAt c s.syn ev.id e then
      let syn' := (ev.id, sig) :: s.syn
      let unf' := nextUnf c s.unf syn' ev wt
      if W < s.spent + wt + sumLo unf' then st.rejectNeed
      else k { unf := unf', syn := syn', spent := s.spent + wt, acc := s.acc ||| bitsOf t L } st
    else st.rejectMis

/-- Reduce `w` by the pivots, top bit first. -/
def reduceW (piv : Array Nat) : Nat → Nat → Bool
  | 0, w => w == 0
  | fuel + 1, w =>
    if w = 0 then true
    else
      let p := piv.getD w.log2 0
      if p = 0 then false else reduceW piv fuel (w ^^^ p)

/-- `true` only if `w` is a sum of stabilizer rows. -/
def inSpan (c : Ctx) (w : Nat) : Bool := reduceW c.piv (c.n + 1) w

def leaf (c : Ctx) (s : State) (st : Stats) : Stats :=
  if inSpan c s.acc then st.leafOk else st.fail

/-- List the words of slice `ev` at state `s` and pass them to `accept`. -/
def expand (c : Ctx) (W : Nat) (k : State → Stats → Stats) (s : State) (ev : UEnt)
    (st : Stats) : Stats :=
  let cap := capFor W s ev
  if cap < ev.lo then st
  else
    let t := c.tab ev.id
    listing t (knownCells c s.unf ev.id) (accept c W k s ev) Stats.tick cap
      (targetArr c s ev.id) [] ⟨0, t.ban0⟩ st

/-- The search below a state; the first argument bounds the number of unfixed slices. -/
def search (c : Ctx) (W : Nat) : Nat → State → Stats → Stats
  | 0, s, st => if s.unf.isEmpty then leaf c s st.node else st.node.fail
  | d + 1, s, st =>
    if s.unf.isEmpty then leaf c s st.node
    else s.unf.foldl (fun st' ev => expand c W (search c W d) s ev st') st.node

/-! ## Root states and jobs -/

/-- The root state for an active set: nothing fixed, all other slices empty. -/
def rootState (c : Ctx) (A : List Nat) : State :=
  let unf0 : List UEnt := A.map fun v => { id := v, lo := 1, prio := 0 }
  { unf := unf0.map fun e =>
      { id := e.id, lo := slFloor c unf0 [] e.id, prio := prioOf c unf0 e.id }
    syn := []
    spent := 0
    acc := 0 }

/-- A root job: the active set, the root slice, its least position `q`, and its second-least
position `p` (`p = 0` stands for the one-element word `{q}`). -/
structure Job where
  act : List Nat
  v : Nat
  q : Nat
  p : Nat

def runJob (c : Ctx) (W : Nat) (job : Job) (st : Stats) : Stats :=
  let s := rootState c job.act
  match s.unf.find? (fun e => e.id == job.v) with
  | none => st
  | some ev =>
    let t := c.tab ev.id
    let d := s.unf.length
    if job.p = 0 then accept c W (search c W d) s ev [job.q] st
    else
      let cap := capFor W s ev
      if cap < 2 then st
      else
        let sig := xorSig t.E (xorSig t.E (targetArr c s ev.id) (t.col.getD job.q #[]))
          (t.col.getD job.p #[])
        listing t (knownCells c s.unf ev.id) (accept c W (search c W d) s ev) Stats.tick
          (cap - 2) sig [job.p, job.q] ⟨job.p + 1, t.ban0⟩ st

/-- All sublists. -/
def subLists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: r => (subLists r).map (fun l => x :: l) ++ subLists r

/-- An active set is searched if it is a single slice or contains two neighbouring slices. -/
def admissible (c : Ctx) (A : List Nat) : Bool :=
  A.length == 1 ||
    A.any fun u => (List.range (c.tab u).E).any fun e => A.contains ((c.tab u).neiAt e)

/-- The least positions allowed for the root slice. -/
def rootQs (c : Ctx) (v : Nat) : List Nat :=
  (List.range (c.tab v).nQ).filter fun q => !c.shift || q % c.M == 0

def jobsOf (c : Ctx) (W : Nat) : List Job :=
  ((subLists (List.range c.NS)).filter (admissible c)).flatMap fun A =>
    let s := rootState c A
    s.unf.flatMap fun ev =>
      let cap := capFor W s ev
      if cap < ev.lo then []
      else
        (rootQs c ev.id).flatMap fun q =>
          (⟨A, ev.id, q, 0⟩ : Job) ::
            (if cap < 2 then []
             else (List.range (c.tab ev.id).nQ).filterMap fun p =>
               if q < p then some (⟨A, ev.id, q, p⟩ : Job) else none)

def jobsArr (c : Ctx) (W : Nat) : Array Job := (jobsOf c W).toArray

/-- The counters of job `j` (all zero if there is no such job). -/
def jobStats (c : Ctx) (W : Nat) (jobs : Array Job) (j : Nat) : Stats :=
  match jobs[j]? with
  | some job => runJob c W job {}
  | none => {}

/-! ## Checking the tables against the file -/

def allR (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

/-- The sum of the masks of the stabilizer rows selected by `comb`. -/
def xorSel (S : List (List Nat)) (comb : Nat) : Nat :=
  (List.range S.length).foldl (fun a k => if comb.testBit k then a ^^^ maskOf (S.getD k []) else a) 0

/-- Shift of a position: `M f + t ↦ M f + (t + 1) mod M`. -/
def shG (M g : Nat) : Nat := M * (g / M) + (g % M + 1) % M

/-- Two lists have the same elements. -/
def sameSet (a b : List Nat) : Bool :=
  (a.all fun q => b.contains q) && (b.all fun q => a.contains q)

/-- The local and the file numbering are inverse bijections. -/
def chkBij (c : Ctx) : Bool :=
  allR c.n (fun g =>
    decide (c.slAt g < c.NS) && decide (c.locAt g < (c.tab (c.slAt g)).nQ) &&
      (c.tab (c.slAt g)).q (c.locAt g) == g) &&
  allR c.NS (fun v => allR (c.tab v).nQ fun l =>
    decide ((c.tab v).q l < c.n) && c.slAt ((c.tab v).q l) == v && c.locAt ((c.tab v).q l) == l)

/-- Every cell is shared by two different slices, with the same list of rows. -/
def chkPair (c : Ctx) : Bool :=
  allR c.NS fun v => allR (c.tab v).E fun e =>
    let u := (c.tab v).neiAt e
    let e' := (c.tab v).revAt e
    decide (u < c.NS) && decide (e' < (c.tab u).E) && (c.tab u).neiAt e' == v &&
      (c.tab u).revAt e' == e && u != v && (c.tab u).rowsAt e' == (c.tab v).rowsAt e

/-- Every syndrome row is listed in some cell. -/
def chkCover (H : List (List Nat)) (c : Ctx) : Bool :=
  allR H.length fun i =>
    let v := c.rowV.getD i 0
    let e := c.rowE.getD i 0
    let b := c.rowB.getD i 0
    decide (v < c.NS) && decide (e < (c.tab v).E) && decide (b < ((c.tab v).rowsAt e).size) &&
      (c.tab v).rowAt e b == i

/-- Row `b` of cell `e` of slice `v` lies in the two slices of the cell, and the column masks of
slice `v` say exactly which of its qubits are in the row. -/
def chkRows (H : List (List Nat)) (c : Ctx) : Bool :=
  allR c.NS fun v => allR (c.tab v).E fun e => allR ((c.tab v).rowsAt e).size fun b =>
    let row := H.getD ((c.tab v).rowAt e b) []
    (row.all fun g =>
      decide (g < c.n) && (c.slAt g == v || c.slAt g == (c.tab v).neiAt e) &&
        (c.slAt g != v || ((c.tab v).c (c.locAt g) e).testBit b)) &&
    allR (c.tab v).nQ fun l => !((c.tab v).c l e).testBit b || row.contains ((c.tab v).q l)

/-- Column masks have no bit beyond the rows of the cell; `inc` lists every incidence; `cw`
bounds the column weights; where `nz` is set no column is zero. -/
def chkCols (c : Ctx) : Bool :=
  allR c.NS fun v => allR (c.tab v).E fun e => allR (c.tab v).nQ fun l =>
    let x := (c.tab v).c l e
    x >>> ((c.tab v).rowsAt e).size == 0 &&
      decide (popc 64 x ≤ (c.tab v).cwAt e) && decide ((c.tab v).cwAt e < 64) &&
      (!(c.tab v).nzAt e || x != 0) &&
      allR ((c.tab v).rowsAt e).size fun b => !x.testBit b || ((c.tab v).incAt e b).contains l

def chkMisc (c : Ctx) : Bool :=
  allR c.NS fun v =>
    (c.tab v).allq == List.range (c.tab v).nQ &&
      (c.tab v).ban0 == Array.replicate (c.tab v).nQ false

/-- Every pivot is the sum of the stabilizer rows it claims to be. -/
def chkPiv (S : List (List Nat)) (c : Ctx) : Bool :=
  allR c.piv.size fun i => c.piv.getD i 0 == xorSel S (c.pcomb.getD i 0)

/-- The shift maps every row to a row with the same elements, and commutes with the local
numbering. -/
def shiftOK (n : Nat) (H S : List (List Nat)) (c : Ctx) : Bool :=
  decide (0 < c.M) && n % c.M == 0 &&
    (H.all fun r => H.any fun r' => sameSet (r.map (shG c.M)) r') &&
    (S.all fun r => S.any fun r' => sameSet (r.map (shG c.M)) r') &&
    allR c.NS fun v => allR (c.tab v).nQ fun l =>
      decide (shG c.M l < (c.tab v).nQ) && (c.tab v).q (shG c.M l) == shG c.M ((c.tab v).q l)

/-- All properties of the tables of one sector that the soundness proof uses. -/
def checkCtx (f : CodeFile) (sec : Sec) (c : Ctx) : Bool :=
  c.n == f.n && chkBij c && chkPair c && chkCover (hRows f sec) c && chkRows (hRows f sec) c &&
    chkCols c && chkMisc c && chkPiv (sRows f sec) c &&
    (!c.shift || shiftOK f.n (hRows f sec) (sRows f sec) c)

/-! ## Building the tables (untrusted: everything used is re-checked by `checkCtx`) -/

/-- The fibres of slice `v`.  Sector Z: column `v` of `U`, row `v - a` of `V`.  Sector X: row
`v` of `U`, column `v - a` of `V`. -/
def fibresOf (sec : Sec) (a b v : Nat) : List Nat :=
  if v < a then
    (List.range a).map fun i =>
      match sec with
      | .Z => a * i + v
      | .X => a * v + i
  else
    (List.range b).map fun s =>
      match sec with
      | .Z => a * a + b * (v - a) + s
      | .X => a * a + b * s + (v - a)

/-- Order the rows of a cell as the orbit of its first row under the shift (file order if that
fails). -/
def orbitOrder (M : Nat) (H : Array (List Nat)) (hm : Array Nat) (R : List Nat) : List Nat :=
  match R with
  | [] => []
  | r0 :: _ =>
    let step (i : Nat) : Option Nat :=
      let m := maskOf ((H.getD i []).map (shG M))
      R.find? fun i' => hm.getD i' 0 == m
    let rec go : Nat → Nat → List Nat → Option (List Nat)
      | 0, _, acc => some acc.reverse
      | k + 1, i, acc =>
        match step i with
        | some i' => go k i' (i' :: acc)
        | none => none
    match go (R.length - 1) r0 [r0] with
    | some l => if sameSet l R && l.length == R.length then l else R
    | none => R

def build (f : CodeFile) (sec : Sec) (M a b : Nat) : Ctx := Id.run do
  let n := f.n
  let NS := a + b
  let H := (hRows f sec).toArray
  let S := (sRows f sec).toArray
  -- slices
  let qsOf (v : Nat) : Array Nat :=
    ((fibresOf sec a b v).flatMap fun fb => (List.range M).map fun t => M * fb + t).toArray
  let mut slOf := Array.replicate n NS
  let mut locOf := Array.replicate n 0
  for v in [0:NS] do
    let qv := qsOf v
    for l in [0:qv.size] do
      slOf := slOf.setIfInBounds (qv.getD l 0) v
      locOf := locOf.setIfInBounds (qv.getD l 0) l
  -- cells: `cells[a * r + j]` = the rows meeting U-slice `j` and V-slice `a + r`
  let hm := H.map maskOf
  let mut cells : Array (List Nat) := Array.replicate (a * b) []
  for i' in [0:H.size] do
    let i := H.size - 1 - i'
    let vs := (H.getD i []).map fun g => slOf.getD g NS
    match vs.find? (fun v => v < a), vs.find? (fun v => a ≤ v && v < NS) with
    | some j, some vr => cells := cells.modify (a * (vr - a) + j) (fun l => i :: l)
    | _, _ => pure ()
  cells := cells.map (orbitOrder M H hm)
  -- tables of the slices
  let mut sl : Array SliceTab := #[]
  for v in [0:NS] do
    let qv := qsOf v
    let nQ := qv.size
    let E := if v < a then b else a
    let cellOf (e : Nat) : List Nat := if v < a then cells.getD (a * e + v) [] else cells.getD (a * (v - a) + e) []
    let mut col : Array (Array Nat) := Array.replicate nQ (Array.replicate E 0)
    for e in [0:E] do
      let R := (cellOf e).toArray
      for t in [0:R.size] do
        for g in H.getD (R.getD t 0) [] do
          if slOf.getD g NS == v then
            col := col.modify (locOf.getD g 0) (fun cl => cl.modify e (fun x => x ||| (1 <<< t)))
    let colF := col
    let inc : Array (Array (List Nat)) := (Array.range E).map fun e =>
      (Array.range (cellOf e).length).map fun t =>
        (List.range nQ).filter fun l => ((colF.getD l #[]).getD e 0).testBit t
    let cw : Array Nat := (Array.range E).map fun e =>
      (List.range nQ).foldl (fun m l => max m (popc 64 ((colF.getD l #[]).getD e 0))) 1
    let nz : Array Bool := (Array.range E).map fun e =>
      (List.range nQ).all fun l => (colF.getD l #[]).getD e 0 != 0
    sl := sl.push
      { nQ := nQ, E := E, F := if v < a then a else b, qs := qv, col := col, inc := inc
        nei := (Array.range E).map fun e => if v < a then a + e else e
        rev := (Array.range E).map fun _ => if v < a then v else v - a
        cw := cw, nz := nz
        rows := (Array.range E).map fun e => (cellOf e).toArray
        allq := List.range nQ
        ban0 := Array.replicate nQ false }
  -- where each row is listed
  let mut rowV := Array.replicate H.size 0
  let mut rowE := Array.replicate H.size 0
  let mut rowB := Array.replicate H.size 0
  for j in [0:a] do
    for r in [0:b] do
      let R := (cells.getD (a * r + j) []).toArray
      for t in [0:R.size] do
        rowV := rowV.setIfInBounds (R.getD t 0) j
        rowE := rowE.setIfInBounds (R.getD t 0) r
        rowB := rowB.setIfInBounds (R.getD t 0) t
  -- pivots of the stabilizer span
  let mut piv := Array.replicate n 0
  let mut pcomb := Array.replicate n 0
  for k in [0:S.size] do
    let mut w := maskOf (S.getD k [])
    let mut cb := 1 <<< k
    for _ in [0:n + 1] do
      if w != 0 then
        let i := w.log2
        let p := piv.getD i 0
        if p == 0 then
          piv := piv.setIfInBounds i w
          pcomb := pcomb.setIfInBounds i cb
          w := 0
        else
          w := w ^^^ p
          cb := cb ^^^ pcomb.getD i 0
  let c0 : Ctx :=
    { n := n, M := M, shift := false, sl := sl, slOf := slOf, locOf := locOf, rowV := rowV
      rowE := rowE, rowB := rowB, piv := piv, pcomb := pcomb }
  return { c0 with shift := shiftOK n (hRows f sec) (sRows f sec) c0 }

/-- The candidate shapes `(M, a, b)` with `n = M (a² + b²)`. -/
def shapes (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range 17).flatMap fun a => (List.range 17).filterMap fun b =>
    if 0 < a ∧ 0 < b ∧ n % (a * a + b * b) = 0 then some (n / (a * a + b * b), a, b) else none

/-- The tables of a sector: those of the first candidate shape that passes `checkCtx`. -/
def mkCtx (f : CodeFile) (sec : Sec) : Ctx :=
  match (shapes f.n).find? (fun s => checkCtx f sec (build f sec s.1 s.2.1 s.2.2)) with
  | some s => build f sec s.1 s.2.1 s.2.2
  | none => build f sec 1 1 1

/-! ## The functions of the soundness theorem -/

/-- A row has no repeated entry. -/
def nodupB (l : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: r => !r.contains x && nodupB r

/-- The two families of rows commute, and no row repeats a qubit or leaves the range. -/
def commOK (f : CodeFile) : Bool :=
  (f.hx.all fun r => nodupB r && r.all fun q => decide (q < f.n)) &&
  (f.hz.all fun r => nodupB r && r.all fun q => decide (q < f.n)) &&
  f.hx.all fun r => f.hz.all fun r' => (r.countP fun q => r'.contains q) % 2 == 0

/-- The input test: the tables of both sectors are correct for this file, and the checks
commute. -/
def checkInput (f : CodeFile) : Bool :=
  checkCtx f .Z (mkCtx f .Z) && checkCtx f .X (mkCtx f .X) && commOK f

/-- Number of jobs for cutoff `W` in a sector. -/
def numJobs (f : CodeFile) (W : Nat) (sec : Sec) : Nat := (jobsArr (mkCtx f sec) W).size

/-- Job `j` found no zero-syndrome word outside the stabilizer span. -/
def checkJob (f : CodeFile) (W : Nat) (sec : Sec) (j : Nat) : Bool :=
  (jobStats (mkCtx f sec) W (jobsArr (mkCtx f sec) W) j).bad == 0

end QEDVerify.Check08
