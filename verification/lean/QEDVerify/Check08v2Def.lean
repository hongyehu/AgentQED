/-
Verified checker for the "slices with a shared budget" search, generation 2: definitions.

Generation 1 (`Check08Def.lean`, frozen) certifies code9.  Generation 2 adds the rules that
code8 needs.  It reuses the tables, the states, the event merge, the candidate loop and the span
test of generation 1 and changes four things:

* **Single-slice ("pure") active sets**: the kernel of the slice, C8-R6 (b), with `m` bases whose
  free positions are disjoint (`KCert`, `chkCert`, `chkKern`).  A kernel word of weight `≤ W` is
  a sum of at most `W / m` vectors of one of the bases; these sums are tested (`runPure`, `kenumB`).
* **Affine shortcut**: when the kernel of the slice map restricted to the known cells has
  dimension at most 10, the words with the required syndrome are `a₀ + kernel`; they are
  enumerated instead of searched (`affCert`, `solveK`, `affLeaf`).  C8-R12.
* **Dictionary of small words**: when at most three qubits may still be added and some cell is
  known, the completions are looked up in a table of all words of at most three qubits of the
  slice, keyed by their syndrome in that cell (`buildDict`, `dictBucket`, `tryWord`).  C8-R11.
* **Stabilizer majority** (strict form): a slice word is rejected if the words fixed so far meet
  some stabilizer row in more than half of its qubits (`majOK`).  C8-R4, without the tie rule.
* **Isolated-odd bound**: the stop rule and the floors count the unsatisfied rows of a cell that
  no column joins to another unsatisfied row (`isoCount`, `cellLB2`), and reject an odd residual
  in a cell all of whose columns have even weight.  C8-R13 (b), C8-R14.

Not used: the pair-correlation floor (C8-R16), the matching bound (C8-R15), the tie rule of
C8-R4, the common-parity rule of code9.

Lean core only (never Mathlib).  The soundness theorem is `QEDVerify.Check08v2.check08v2_sound`
in `Check08v2Sound.lean`.
-/
import QEDVerify.Check08Def
import Std.Data.HashMap

namespace QEDVerify.Check08v2

open QEDVerify.Check08

/-! ## Tables -/

/-- Certificate for the kernel of the map "slice word ↦ its syndrome in the cells `cells`".
`basis` are kernel words (masks over the local qubits), `free[i]` is a position that only
`basis[i]` contains, `nf` is the mask of the other positions, and `dualT[e][b]` is a set of
positions such that, for every non-free position `l`, the sets `dualT[e][b]` over the rows
`(e, b)` of the column of `l` add up to `{l}` on the non-free positions (`chkCert`). -/
structure KCert where
  cells : List Nat
  basis : List Nat
  free : List Nat
  nf : Nat
  dualT : Array (Array Nat)

instance : Inhabited KCert := ⟨⟨[], [], [], 0, #[]⟩⟩

/-- A word of at most three local qubits (each below 255) as one number. -/
def packW : List Nat → Nat
  | [] => 0
  | q :: r => (q + 1) + 256 * packW r

def unpackW : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, p => if p = 0 then [] else (p % 256 - 1) :: unpackW f (p / 256)

/-- The syndrome of a slice word in one cell. -/
def sigCellD (t : SliceTab) (L : List Nat) (e : Nat) : Nat := L.foldl (fun a l => a ^^^ t.c l e) 0

/-- Syndrome in a fixed cell ↦ the packed words of at most three qubits with that syndrome. -/
abbrev Dict := Std.HashMap Nat (List Nat)

def dictEmit (t : SliceTab) (e : Nat) (L : List Nat) (m : Dict) : Dict :=
  m.insert (sigCellD t L e) (packW L :: m.getD (sigCellD t L e) [])

/-- All words of at most three qubits of the slice, listed by the listing of generation 1 with
no known cell, filed under their syndrome in cell `e`. -/
def buildDict (t : SliceTab) (e : Nat) : Dict :=
  listing t [] (dictEmit t e) id 3 #[] [] ⟨0, t.ban0⟩ ∅

/-- The tables of generation 2: those of generation 1 and the additions. -/
structure Ctx2 where
  base : Ctx
  /-- `adj[v][e][b]`: the rows of cell `e` of slice `v` joined to row `b` by some column -/
  adj : Array (Array (Array Nat))
  /-- `even[v][e]`: every column of slice `v` has even weight in cell `e` -/
  even : Array (Array Bool)
  /-- the stabilizer rows -/
  srows : Array (List Nat)
  /-- `sinc[g]`: indices of the stabilizer rows to test when qubit `g` is added -/
  sinc : Array (List Nat)
  /-- kernel certificates of each slice (all cells), with pairwise disjoint free positions -/
  kern : Array (List KCert)
  /-- `acert[v][m]`: kernel certificate of slice `v` for the cells with mask `m`, if the kernel
  is small -/
  acert : Array (Array (Option KCert))
  /-- `dict[v][e]`: the dictionary of slice `v` for cell `e` (built on first use) -/
  dict : Array (Array (Thunk Dict))

namespace Ctx2

def adjAt (c : Ctx2) (v e : Nat) : Array Nat := (c.adj.getD v #[]).getD e #[]
def evenAt (c : Ctx2) (v e : Nat) : Bool := (c.even.getD v #[]).getD e false
def kernsAt (c : Ctx2) (v : Nat) : List KCert := c.kern.getD v []
def dictAt (c : Ctx2) (v e : Nat) : Dict := ((c.dict.getD v #[]).getD e (Thunk.pure ∅)).get

end Ctx2

/-! ## Statistics -/

structure Stats2 where
  bad : Nat := 0
  nodes : Nat := 0
  locals : Nat := 0
  leaves : Nat := 0
  rejWt : Nat := 0
  rejMis : Nat := 0
  rejNeed : Nat := 0
  rejMaj : Nat := 0

namespace Stats2

def tick (s : Stats2) : Stats2 := { s with locals := s.locals + 1 }
def node (s : Stats2) : Stats2 := { s with nodes := s.nodes + 1 }
def fail (s : Stats2) : Stats2 := { s with bad := s.bad + 1 }
def leafOk (s : Stats2) : Stats2 := { s with leaves := s.leaves + 1 }
def rejectWt (s : Stats2) : Stats2 := { s with rejWt := s.rejWt + 1 }
def rejectMis (s : Stats2) : Stats2 := { s with rejMis := s.rejMis + 1 }
def rejectNeed (s : Stats2) : Stats2 := { s with rejNeed := s.rejNeed + 1 }
def rejectMaj (s : Stats2) : Stats2 := { s with rejMaj := s.rejMaj + 1 }

end Stats2

/-! ## Bounds inside one cell -/

/-- Among the set bits `b` of `y`, the number of those with `adjE[b] ∩ x = ∅`. -/
def isoCount (adjE : Array Nat) (x : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, y =>
    if y = 0 then 0
    else
      (if adjE.getD y.log2 0 &&& x = 0 then 1 else 0) + isoCount adjE x f (y ^^^ (1 <<< y.log2))

/-- Lower bound for the number of columns of weight `≤ cw` whose sum is `x`: every isolated
unsatisfied row needs a column of its own.  If all columns have even weight (`ev`) an odd `x` is
impossible. -/
def cellLB2 (cw : Nat) (ev : Bool) (adjE : Array Nat) (x : Nat) : Nat :=
  if 64 ≤ popc 64 x then 0
  else if ev && popc 64 x % 2 == 1 then 1000000
  else isoCount adjE x 64 x + (popc 64 x - isoCount adjE x 64 x + cw - 1) / cw

def cellLBAt (c : Ctx2) (v e x : Nat) : Nat :=
  cellLB2 ((c.base.tab v).cwAt e) (c.evenAt v e) (c.adjAt v e) x

def stopRule2 (c : Ctx2) (v : Nat) (K : List Nat) (sig : Array Nat) (left : Nat) : Bool :=
  K.any fun e => decide (left < cellLBAt c v e (sig.getD e 0))

def cellFloor2 (c : Ctx2) (v e x : Nat) : Nat :=
  if x = 0 then (if (c.base.tab v).nzAt e then 2 else 1) else cellLBAt c v e x

def slFloor2 (c : Ctx2) (unf : List UEnt) (syn : List (Nat × Array Nat)) (u : Nat) : Nat :=
  (knownCells c.base unf u).foldl (fun m e => max m (cellFloor2 c u e (tgtAt c.base syn u e))) 1

/-! ## Kernel certificates: the affine shortcut -/

/-- The sum of the sets `dualT[e][b]` over the set bits `(e, b)` of the syndrome `s`. -/
def solveK (t : SliceTab) (k : KCert) (s : Nat → Nat) : Nat :=
  k.cells.foldl (fun a e =>
    (List.range (t.rowsAt e).size).foldl
      (fun a b => if (s e).testBit b then a ^^^ (k.dualT.getD e #[]).getD b 0 else a) a) 0

/-- The certificate for the known cells `K` of slice `v`, if there is one with a kernel of
dimension at most 10. -/
def affCert (c : Ctx2) (v : Nat) (K : List Nat) : Option KCert :=
  match (c.acert.getD v #[]).getD (maskOf K) none with
  | some k => if k.cells == K && decide (k.basis.length ≤ 10) then some k else none
  | none => none

/-- The number of set bits of the numbers below `2^16`. -/
def popTab : Array Nat := Array.ofFn (n := 65536) fun i => popc 17 i.val

/-- Number of set bits of a number below `2^48` (never more than the true number). -/
def pop48 (x : Nat) : Nat :=
  popTab.getD (x % 65536) 0 + popTab.getD ((x >>> 16) % 65536) 0 + popTab.getD (x >>> 32) 0

/-- Number of set bits, 48 bits at a time (never more than the true number). -/
def popcChunks : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f + 1, w, acc =>
    if w = 0 then acc else popcChunks f (w >>> 48) (acc + pop48 (w % 281474976710656))

/-- The set bits of `z`, highest first. -/
def bitsDesc : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, z => if z = 0 then [] else z.log2 :: bitsDesc f (z ^^^ (1 <<< z.log2))

/-- All sums of `acc` with a subfamily of the list. -/
def kenum {α : Type} (leaf : Nat → α → α) : List Nat → Nat → α → α
  | [], acc, st => leaf acc st
  | b :: bs, acc, st => kenum leaf bs (acc ^^^ b) (kenum leaf bs acc st)

/-- All sums of `acc` with at most `m` entries of the list. -/
def kenumB {α : Type} (leaf : Nat → α → α) : List Nat → Nat → Nat → α → α
  | [], _, acc, st => leaf acc st
  | _ :: _, 0, acc, st => leaf acc st
  | b :: bs, m + 1, acc, st => kenumB leaf bs m (acc ^^^ b) (kenumB leaf bs (m + 1) acc st)

/-- A candidate `z` of the affine shortcut: emitted if it has at most `left` qubits, none
banned, and the residual syndrome on the known cells. -/
def affLeaf {α : Type} (t : SliceTab) (K : List Nat) (emit : List Nat → α → α) (left : Nat)
    (sig : Array Nat) (w : List Nat) (ban : Ban) (z : Nat) (a : α) : α :=
  if left < popcChunks 64 z 0 then a
  else if (bitsDesc (t.nQ + 1) z).all (fun q => !ban.mem q) &&
      K.all (fun e => sigCellD t (bitsDesc (t.nQ + 1) z) e == sig.getD e 0) then
    emit (bitsDesc (t.nQ + 1) z ++ w) a
  else a

/-! ## The dictionary of small words -/

/-- The known cell whose dictionary bucket for the residual is shortest, with that bucket. -/
def pickCell (c : Ctx2) (v : Nat) (K : List Nat) (sig : Array Nat) : Option (Nat × List Nat) :=
  K.foldl (fun best e =>
    match best with
    | none => some (e, (c.dictAt v e).getD (sig.getD e 0) [])
    | some (e0, l0) =>
      if ((c.dictAt v e).getD (sig.getD e 0) []).length < l0.length then
        some (e, (c.dictAt v e).getD (sig.getD e 0) [])
      else some (e0, l0)) none

/-- The candidates for the last `left ≤ 3` qubits, if some cell is known. -/
def dictBucket (c : Ctx2) (v : Nat) (K : List Nat) (sig : Array Nat) (left : Nat) :
    Option (List Nat) :=
  if decide (left ≤ 3) && decide ((c.base.tab v).nQ < 256) then
    match pickCell c v K sig with
    | some (_, l) => some l
    | none => none
  else none

/-- Emit the packed word `p` if it has at most `left` qubits, none banned, and the residual
syndrome on every known cell. -/
def tryWord {α : Type} (t : SliceTab) (K : List Nat) (emit : List Nat → α → α) (left : Nat)
    (sig : Array Nat) (w : List Nat) (ban : Ban) (p : Nat) (a : α) : α :=
  if decide ((unpackW 3 p).length ≤ left) && (unpackW 3 p).all (fun q => !ban.mem q) &&
      K.all (fun e => sigCellD t (unpackW 3 p) e == sig.getD e 0) then
    emit (unpackW 3 p ++ w) a
  else a

def listing2 {α : Type} (c : Ctx2) (v : Nat) (K : List Nat) (emit : List Nat → α → α)
    (tick : α → α) : Nat → Array Nat → List Nat → Ban → α → α
  | 0, sig, w, _, a =>
    if stopRule2 c v K sig 0 then tick a else emit w (tick a)
  | left + 1, sig, w, ban, a =>
    if stopRule2 c v K sig (left + 1) then tick a
    else
      match affCert c v K with
      | some k =>
        kenum (affLeaf (c.base.tab v) K emit (left + 1) sig w ban) k.basis
          (solveK (c.base.tab v) k (fun e => sig.getD e 0) &&& k.nf) (tick a)
      | none =>
      match dictBucket c v K sig (left + 1) with
      | some bucket =>
        bucket.foldl (fun a' p => tryWord (c.base.tab v) K emit (left + 1) sig w ban p a') (tick a)
      | none =>
      match firstOdd K sig with
      | some e =>
        branch
          (fun q ban' a' =>
            listing2 c v K emit tick left
              (xorSig (c.base.tab v).E sig ((c.base.tab v).col.getD q #[])) (q :: w) ban' a')
          ((c.base.tab v).incAt e (pickBit (sig.getD e 0))) ban (tick a)
      | none =>
        branch
          (fun q ban' a' =>
            listing2 c v K emit tick left
              (xorSig (c.base.tab v).E sig ((c.base.tab v).col.getD q #[])) (q :: w) ban' a')
          (c.base.tab v).allq ban (emit w (tick a))

/-! ## Search -/

/-- The words fixed so far (`acc`) meet the row in at most half of its qubits. -/
def overlapOK (acc : Nat) (row : List Nat) : Bool :=
  decide (2 * (row.countP fun g => acc.testBit g) ≤ row.length)

/-- Majority test for the stabilizer rows listed for the qubits of the new word. -/
def majOK (c : Ctx2) (t : SliceTab) (acc : Nat) (L : List Nat) : Bool :=
  L.all fun l => (c.sinc.getD (t.q l) []).all fun h => overlapOK acc (c.srows.getD h [])

def nextUnf2 (c : Ctx2) (unf : List UEnt) (syn' : List (Nat × Array Nat)) (ev : UEnt) (wt : Nat) :
    List UEnt :=
  let rest := unf.filter fun eu => eu.id != ev.id
  rest.map fun eu =>
    { id := eu.id
      lo := max (max eu.lo (evFloor wt ev.prio eu.prio eu.id ev.id)) (slFloor2 c rest syn' eu.id)
      prio := prioOf c.base rest eu.id }

def accept2 (c : Ctx2) (W : Nat) (k : State → Stats2 → Stats2) (s : State) (ev : UEnt)
    (L : List Nat) (st : Stats2) : Stats2 :=
  let t := c.base.tab ev.id
  let wt := L.length
  if wt < ev.lo || W < s.spent + wt then st.rejectWt
  else
    let sig := sigOf t L
    if (knownCells c.base s.unf ev.id).all fun e =>
        sig.getD e 0 == tgtAt c.base s.syn ev.id e then
      let syn' := (ev.id, sig) :: s.syn
      let unf' := nextUnf2 c s.unf syn' ev wt
      if W < s.spent + wt + sumLo unf' then st.rejectNeed
      else if majOK c t (s.acc ||| bitsOf t L) L then
        k { unf := unf', syn := syn', spent := s.spent + wt, acc := s.acc ||| bitsOf t L } st
      else st.rejectMaj
    else st.rejectMis

def leaf2 (c : Ctx2) (s : State) (st : Stats2) : Stats2 :=
  if inSpan c.base s.acc then st.leafOk else st.fail

def expand2 (c : Ctx2) (W : Nat) (k : State → Stats2 → Stats2) (s : State) (ev : UEnt)
    (st : Stats2) : Stats2 :=
  let cap := capFor W s ev
  if cap < ev.lo then st
  else
    listing2 c ev.id (knownCells c.base s.unf ev.id) (accept2 c W k s ev) Stats2.tick cap
      (targetArr c.base s ev.id) [] ⟨0, (c.base.tab ev.id).ban0⟩ st

def search2 (c : Ctx2) (W : Nat) : Nat → State → Stats2 → Stats2
  | 0, s, st => if s.unf.isEmpty then leaf2 c s st.node else st.node.fail
  | d + 1, s, st =>
    if s.unf.isEmpty then leaf2 c s st.node
    else s.unf.foldl (fun st' ev => expand2 c W (search2 c W d) s ev st') st.node

def rootState2 (c : Ctx2) (A : List Nat) : State :=
  let unf0 : List UEnt := A.map fun v => { id := v, lo := 1, prio := 0 }
  { unf := unf0.map fun e =>
      { id := e.id, lo := slFloor2 c unf0 [] e.id, prio := prioOf c.base unf0 e.id }
    syn := []
    spent := 0
    acc := 0 }

/-- A root job of a mixed active set, as in generation 1. -/
def runMixed (c : Ctx2) (W : Nat) (job : Job) (st : Stats2) : Stats2 :=
  let s := rootState2 c job.act
  match s.unf.find? (fun e => e.id == job.v) with
  | none => st
  | some ev =>
    let t := c.base.tab ev.id
    let d := s.unf.length
    if job.p = 0 then accept2 c W (search2 c W d) s ev [job.q] st
    else
      let cap := capFor W s ev
      if cap < 2 then st
      else
        let sig := xorSig t.E (xorSig t.E (targetArr c.base s ev.id) (t.col.getD job.q #[]))
          (t.col.getD job.p #[])
        listing2 c ev.id (knownCells c.base s.unf ev.id) (accept2 c W (search2 c W d) s ev)
          Stats2.tick (cap - 2) sig [job.p, job.q] ⟨job.p + 1, t.ban0⟩ st

/-! ## Single-slice active sets: the kernel of a slice -/

/-- The qubits of a slice word given as a mask over the local qubits, as a mask over all qubits. -/
def gmask (t : SliceTab) (w : Nat) : Nat :=
  (List.range t.nQ).foldl (fun a l => if w.testBit l then a ||| (1 <<< t.q l) else a) 0

/-- A kernel word of slice `v`: if it is not zero and has at most `W` qubits it must be a sum of
stabilizer rows. -/
def pureLeaf (c : Ctx2) (W v : Nat) (w : Nat) (st : Stats2) : Stats2 :=
  if w = 0 then st
  else if W < popcChunks 64 w 0 then st
  else if inSpan c.base (gmask (c.base.tab v) w) then st.leafOk else st.fail

/-- Job `j` of slice `v`: the kernel words that are sums of at most `W / m` vectors of the
`j`-th basis, where `m` is the number of bases of the slice.  The bases have pairwise disjoint
sets of free positions, a kernel word is the sum of the basis vectors at whose free position it
has a qubit, so a word of at most `W` qubits is such a sum for one of the bases. -/
def runPure (c : Ctx2) (W v j : Nat) (st : Stats2) : Stats2 :=
  match (c.kernsAt v)[j]? with
  | some k => kenumB (pureLeaf c W v) k.basis (W / (c.kernsAt v).length) 0 st
  | none => st

/-! ## Jobs -/

inductive Job2 where
  | mixed (j : Job)
  | pure (v j : Nat)

/-- An active set with two neighbouring slices. -/
def mixedSet (c : Ctx) (A : List Nat) : Bool :=
  A.any fun u => (List.range (c.tab u).E).any fun e => A.contains ((c.tab u).neiAt e)

def mixedJobs (c : Ctx2) (W : Nat) : List Job :=
  ((subLists (List.range c.base.NS)).filter (mixedSet c.base)).flatMap fun A =>
    let s := rootState2 c A
    s.unf.flatMap fun ev =>
      let cap := capFor W s ev
      if cap < ev.lo then []
      else
        (rootQs c.base ev.id).flatMap fun q =>
          (⟨A, ev.id, q, 0⟩ : Job) ::
            (if cap < 2 then []
             else (List.range (c.base.tab ev.id).nQ).filterMap fun p =>
               if q < p then some (⟨A, ev.id, q, p⟩ : Job) else none)

def pureJobs (c : Ctx2) : List Job2 :=
  (List.range c.base.NS).flatMap fun v =>
    (List.range (c.kernsAt v).length).map fun j => Job2.pure v j

def jobsOf2 (c : Ctx2) (W : Nat) : List Job2 :=
  (mixedJobs c W).map Job2.mixed ++ pureJobs c

def jobsArr2 (c : Ctx2) (W : Nat) : Array Job2 := (jobsOf2 c W).toArray

def runJob2 (c : Ctx2) (W : Nat) (job : Job2) (st : Stats2) : Stats2 :=
  match job with
  | .mixed j => runMixed c W j st
  | .pure v j => runPure c W v j st

def jobStats2 (c : Ctx2) (W : Nat) (jobs : Array Job2) (j : Nat) : Stats2 :=
  match jobs[j]? with
  | some job => runJob2 c W job {}
  | none => {}

/-! ## Checking the additional tables -/

/-- The syndrome in cell `e` of the slice word with mask `w`. -/
def sigMask (t : SliceTab) (w e : Nat) : Nat :=
  (List.range t.nQ).foldl (fun a l => if w.testBit l then a ^^^ t.c l e else a) 0

/-- `adj` lists every pair of rows joined by a column; `even` only marks cells whose columns
all have even weight. -/
def chkAdj (c : Ctx2) : Bool :=
  allR c.base.NS fun v => allR (c.base.tab v).E fun e => allR (c.base.tab v).nQ fun l =>
    let x := (c.base.tab v).c l e
    (!(c.evenAt v e) || popc 64 x % 2 == 0) &&
      allR ((c.base.tab v).rowsAt e).size fun b =>
        !x.testBit b ||
          (x ||| ((c.adjAt v e).getD b 0 ||| (1 <<< b))) == ((c.adjAt v e).getD b 0 ||| (1 <<< b))

/-- The certificate `k` is valid for the slice `t`. -/
def chkCert (t : SliceTab) (k : KCert) : Bool :=
  (k.cells.all fun e => decide (e < t.E)) &&
  k.basis.length == k.free.length &&
  k.nf >>> t.nQ == 0 &&
  (allR t.nQ fun l => k.nf.testBit l == !k.free.contains l) &&
  (allR k.basis.length fun i =>
    decide (k.free.getD i 0 < t.nQ) && k.basis.getD i 0 >>> t.nQ == 0 &&
    (allR k.basis.length fun j => (k.basis.getD i 0).testBit (k.free.getD j 0) == (i == j)) &&
    (k.cells.all fun e => sigMask t (k.basis.getD i 0) e == 0)) &&
  (allR t.nQ fun l =>
    !k.nf.testBit l || (solveK t k (fun e => t.c l e) &&& k.nf) == 1 <<< l)

/-- The kernel certificates of every slice: at least one, each valid for all cells of the slice,
and no position is free in two of them (or twice in one). -/
def chkKern (c : Ctx2) : Bool :=
  allR c.base.NS fun v =>
    ((c.kernsAt v).all fun k =>
      chkCert (c.base.tab v) k && k.cells == List.range (c.base.tab v).E) &&
    decide ((c.kernsAt v).flatMap fun k => k.free).Nodup && !(c.kernsAt v).isEmpty

/-- Every certificate stored for the affine shortcut. -/
def chkAcert (c : Ctx2) : Bool :=
  allR c.base.NS fun v => allR (c.acert.getD v #[]).size fun m =>
    match (c.acert.getD v #[]).getD m none with
    | some k => chkCert (c.base.tab v) k
    | none => true

def checkCtx2 (f : CodeFile) (sec : Sec) (c : Ctx2) : Bool :=
  checkCtx f sec c.base && chkAdj c && c.srows.toList == sRows f sec && chkKern c && chkAcert c

/-! ## Building the additional tables (untrusted) -/

/-- Kernel basis, free positions and dual sets for the cells `cells` of the slice `t`, by
elimination with the qubits taken in the order `ord` (`vec l` = the column of `l` on these
cells, cell `e` in bits `64 e …`).  A qubit is free when its column is a sum of earlier ones. -/
def kernCertOrd (t : SliceTab) (cells : List Nat) (ord : List Nat) : KCert := Id.run do
  let vec (l : Nat) : Nat := cells.foldl (fun s e => s ||| (t.c l e <<< (64 * e))) 0
  let R := 64 * t.E
  let mut psyn : Array Nat := Array.replicate R 0
  let mut pw : Array Nat := Array.replicate R 0
  let mut basis : Array Nat := #[]
  let mut free : Array Nat := #[]
  let mut pivCols : Array Nat := #[]
  let mut nf := 0
  for l in ord do
    let mut s := vec l
    let mut w := 1 <<< l
    for _ in [0:R + 1] do
      if s != 0 && psyn.getD s.log2 0 != 0 then
        w := w ^^^ pw.getD s.log2 0
        s := s ^^^ psyn.getD s.log2 0
    if s == 0 then
      basis := basis.push w
      free := free.push l
    else
      psyn := psyn.setIfInBounds s.log2 s
      pw := pw.setIfInBounds s.log2 w
      pivCols := pivCols.push l
      nf := nf ||| (1 <<< l)
  -- reduced echelon form of the pivot columns, with the combinations
  let mut rows : Array (Nat × Nat × Nat) := #[]   -- (vector, combination, pivot bit)
  for l in pivCols do
    let mut s := vec l
    let mut cb := 1 <<< l
    for r in rows do
      if s.testBit r.2.2 then
        s := s ^^^ r.1
        cb := cb ^^^ r.2.1
    let kb := s.log2
    let s0 := s
    let cb0 := cb
    rows := rows.map fun r => if r.1.testBit kb then (r.1 ^^^ s0, r.2.1 ^^^ cb0, r.2.2) else r
    rows := rows.push (s, cb, kb)
  let mut dualT : Array (Array Nat) := Array.replicate t.E (Array.replicate 64 0)
  for r in rows do
    dualT := dualT.modify (r.2.2 / 64) fun d => d.setIfInBounds (r.2.2 % 64) r.2.1
  return { cells := cells, basis := basis.toList, free := free.toList, nf := nf, dualT := dualT }

def kernCert (t : SliceTab) (cells : List Nat) : KCert :=
  kernCertOrd t cells (List.range t.nQ)

/-- A pseudo-random order of the qubits of a slice. -/
def shuffled (n seed : Nat) : List Nat := Id.run do
  let mut a : Array Nat := Array.range n
  let mut x := seed
  for i' in [0:n] do
    let i := n - 1 - i'
    x := (x * 1103515245 + 12345) % 2147483648
    let j := (x / 65536) % (i + 1)
    let ai := a.getD i 0
    a := (a.setIfInBounds i (a.getD j 0)).setIfInBounds j ai
  return a.toList

/-- Up to four certificates for all cells of a slice with pairwise disjoint free positions: each
one takes first the free positions of the earlier ones, then the other qubits in the order
`perm`; the chain stops when a position would be free a second time. -/
def kernChain (t : SliceTab) (perm : List Nat) : List KCert := Id.run do
  let cells := List.range t.E
  let mut used : List Nat := []
  let mut out : Array KCert := #[]
  for _ in [0:4] do
    let k := kernCertOrd t cells (used ++ perm.filter fun l => !used.contains l)
    if k.free.any (fun l => used.contains l) then break
    out := out.push k
    if k.free.isEmpty then break
    used := used ++ k.free
  return out.toList

/-- The certificates of a slice: the longest chain over a few orders (the first with at least
three certificates, if any).  The natural order always gives at least one certificate. -/
def kernCerts (t : SliceTab) : List KCert := Id.run do
  let mut best := kernChain t (List.range t.nQ)
  for seed in [1:9] do
    if best.length < 3 then
      let ch := kernChain t (shuffled t.nQ seed)
      if ch.length > best.length then best := ch
  return best

/-- `adj[v][e][b]` and `even[v][e]` from the column masks. -/
def buildAdj (base : Ctx) : Array (Array (Array Nat)) × Array (Array Bool) := Id.run do
  let mut adj : Array (Array (Array Nat)) := #[]
  let mut even : Array (Array Bool) := #[]
  for v in [0:base.NS] do
    let t := base.tab v
    let mut adjV : Array (Array Nat) := #[]
    let mut evV : Array Bool := #[]
    for e in [0:t.E] do
      let m := (t.rowsAt e).size
      let mut a : Array Nat := Array.replicate (max m 64) 0
      let mut ev := true
      for l in [0:t.nQ] do
        let x := t.c l e
        if popc 64 x % 2 != 0 then ev := false
        for b in [0:m] do
          if x.testBit b then a := a.modify b fun y => y ||| (x ^^^ (1 <<< b))
      adjV := adjV.push a
      evV := evV.push ev
    adj := adj.push adjV
    even := even.push evV
  return (adj, even)

def buildKern (base : Ctx) : Array (List KCert) :=
  (Array.range base.NS).map fun v => kernCerts (base.tab v)

/-- Certificates for the sets of cells whose kernel has dimension at most 10. -/
def buildAcert (base : Ctx) : Array (Array (Option KCert)) :=
  (Array.range base.NS).map fun v =>
    (Array.range (2 ^ (base.tab v).E)).map fun m =>
      if m = 0 then none
      else
        let k := kernCert (base.tab v) ((List.range (base.tab v).E).filter fun e => m.testBit e)
        if k.basis.length ≤ 10 then some k else none

/-- For every qubit the stabilizer rows that contain it. -/
def buildSinc (n : Nat) (S : Array (List Nat)) : Array (List Nat) := Id.run do
  let mut sinc : Array (List Nat) := Array.replicate n []
  for h' in [0:S.size] do
    let h := S.size - 1 - h'
    for g in S.getD h [] do
      sinc := sinc.modify g fun l => h :: l
  return sinc

/-- The tables of a sector: those of generation 1 (`mkCtx`) and the additions. -/
def mkCtx2 (f : CodeFile) (sec : Sec) : Ctx2 :=
  { base := mkCtx f sec
    adj := (buildAdj (mkCtx f sec)).1
    even := (buildAdj (mkCtx f sec)).2
    srows := (sRows f sec).toArray
    sinc := buildSinc f.n (sRows f sec).toArray
    kern := buildKern (mkCtx f sec)
    acert := buildAcert (mkCtx f sec)
    dict := (Array.range (mkCtx f sec).NS).map fun v =>
      (Array.range ((mkCtx f sec).tab v).E).map fun e =>
        Thunk.mk fun _ => buildDict ((mkCtx f sec).tab v) e }

/-! ## The functions of the soundness theorem -/

def checkInput2 (f : CodeFile) : Bool :=
  checkCtx2 f .Z (mkCtx2 f .Z) && checkCtx2 f .X (mkCtx2 f .X) && commOK f

def numJobs2 (f : CodeFile) (W : Nat) (sec : Sec) : Nat := (jobsArr2 (mkCtx2 f sec) W).size

def checkJob2 (f : CodeFile) (W : Nat) (sec : Sec) (j : Nat) : Bool :=
  (jobStats2 (mkCtx2 f sec) W (jobsArr2 (mkCtx2 f sec) W) j).bad == 0

end QEDVerify.Check08v2
