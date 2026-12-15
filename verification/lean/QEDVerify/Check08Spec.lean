/-
Verified checker for the "slices with a shared budget" search: the notions that the soundness
proof is stated with.  Shared by `Check08Listing`, `Check08Search`, `Check08Bridge`,
`Check08Wlog` and `Check08Sound`.

* `checks f sec`, `stabs f sec` — the syndrome rows and the stabilizer rows of a sector of the
  file, as sets of qubits `Fin f.n`.
* `wordOf c x v` — the part of the operator `x` in slice `v`, as the increasing list of local
  qubit numbers; `vecOf n w` — the operator whose support is the set of bits of the mask `w`.
* `Target c W X` — what the search needs to know about a family `X` of slice words in order to
  find it: see the fields.
-/
import QEDVerify.Check08Def
import QEDVerify.Code08

namespace QEDVerify.Check08

open QEDVerify

/-- The set of qubits `q ∈ {0, …, N-1}` whose number occurs in the list `l`. -/
def rowSet (N : ℕ) (l : List ℕ) : Finset (Fin N) := Finset.univ.filter fun q => q.val ∈ l

theorem mem_rowSet {N : ℕ} {l : List ℕ} {q : Fin N} : q ∈ rowSet N l ↔ q.val ∈ l := by
  unfold rowSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩

/-- The syndrome rows of a sector of the file. -/
def checks (f : CodeFile) (sec : Sec) : Fin (hRows f sec).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((hRows f sec).get i)

/-- The stabilizer rows of a sector of the file. -/
def stabs (f : CodeFile) (sec : Sec) : Fin (sRows f sec).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((sRows f sec).get i)

/-- The value of `x` at qubit number `g` (zero outside the range). -/
def xAt {n : ℕ} (x : Fin n → ZMod 2) (g : ℕ) : ZMod 2 := if h : g < n then x ⟨g, h⟩ else 0

/-- The part of `x` in slice `v`: the local qubits of the slice on which `x` is not zero, in
increasing order. -/
def wordOf (c : Ctx) {n : ℕ} (x : Fin n → ZMod 2) (v : ℕ) : List ℕ :=
  (List.range (c.tab v).nQ).filter fun l => decide (xAt x ((c.tab v).q l) ≠ 0)

/-- The operator whose support is the set of bits of `w`. -/
def vecOf (n : ℕ) (w : ℕ) : Fin n → ZMod 2 := fun q => if w.testBit q.val then 1 else 0

/-- The syndrome of the slice word `L` in cell `e`. -/
def sigCell (t : SliceTab) (L : List ℕ) (e : ℕ) : ℕ := L.foldl (fun a l => a ^^^ t.c l e) 0

/-- The union of all slice words, as a mask over the qubits. -/
def fullMask (c : Ctx) (X : ℕ → List ℕ) : ℕ :=
  (List.range c.NS).foldl (fun a v => a ||| bitsOf (c.tab v) (X v)) 0

/-- The slices with a non-empty word. -/
def activeOf (c : Ctx) (X : ℕ → List ℕ) : List ℕ :=
  (List.range c.NS).filter fun v => !(X v).isEmpty

/-- The key of the event "the slice of entry `e` has weight `k`". -/
def ekey (e : UEnt) (k : ℕ) : ℤ ×ₗ ℕ := toLex ((k : ℤ) + e.prio, e.id)

/-- `ev` is an entry of `unf` whose event has the least key, for the slice weights `wtf`. -/
def LeastAt (unf : List UEnt) (wtf : ℕ → ℕ) (ev : UEnt) : Prop :=
  ev ∈ unf ∧ ∀ eu ∈ unf, ekey ev (wtf ev.id) ≤ ekey eu (wtf eu.id)

/-- What the search uses about the family `X` of slice words it is to find. -/
structure Target (c : Ctx) (W : ℕ) (X : ℕ → List ℕ) : Prop where
  /-- each slice word is an increasing list … -/
  sorted : ∀ v, (X v).Pairwise (· < ·)
  /-- … of local qubits of the slice -/
  lt : ∀ v, ∀ l ∈ X v, l < (c.tab v).nQ
  /-- zero syndrome: the two slices of every cell contribute the same syndrome -/
  cells : ∀ v, v < c.NS → ∀ e, e < (c.tab v).E →
    sigCell (c.tab v) (X v) e =
      sigCell (c.tab ((c.tab v).neiAt e)) (X ((c.tab v).neiAt e)) ((c.tab v).revAt e)
  /-- total weight at most `W` -/
  weight : ((List.range c.NS).map fun v => (X v).length).sum ≤ W
  /-- the active set is one that the job list contains -/
  adm : admissible c (activeOf c X) = true
  /-- if the shift is used, the root slice has its least position at `t = 0` -/
  normal : ∀ ev, LeastAt (rootState c (activeOf c X)).unf (fun v => (X v).length) ev →
    c.shift = true → ∃ q r, X ev.id = q :: r ∧ q % c.M = 0

end QEDVerify.Check08
