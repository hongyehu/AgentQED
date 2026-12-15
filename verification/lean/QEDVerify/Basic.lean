/-
Basic definitions: one sector of a CSS code, logical operators, weight.

A CSS code on a qubit set `Q` is two families of checks `hx`, `hz` (each row a set of
qubits) with `hx · hzᵀ = 0`.  For the Z sector the undetectable operators are
`K = ker hx` and the stabilizers are `S = rowspace hz`; for the X sector the roles are
exchanged.  Every lemma below is about one sector, so we work with a pair `S ≤ K` of
subspaces of `Q → ZMod 2`.
-/
import Mathlib

namespace QEDVerify

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ### Elements of `ZMod 2` -/

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem zmod2_ne_zero {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  revert a; decide

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-! ### Support and weight -/

/-- The support of a binary vector. -/
def supp (v : Q → ZMod 2) : Finset Q := univ.filter fun q => v q ≠ 0

/-- Hamming weight. -/
def wt (v : Q → ZMod 2) : ℕ := (supp v).card

@[simp] theorem mem_supp {v : Q → ZMod 2} {q : Q} : q ∈ supp v ↔ v q ≠ 0 := by
  simp [supp]

theorem supp_zero : supp (0 : Q → ZMod 2) = ∅ := by
  ext q; simp

theorem eq_zero_of_supp_eq_empty {v : Q → ZMod 2} (h : supp v = ∅) : v = 0 := by
  funext q
  by_contra hq
  have : q ∈ supp v := mem_supp.2 hq
  rw [h] at this
  exact absurd this (Finset.notMem_empty q)

theorem eq_zero_of_wt_eq_zero {v : Q → ZMod 2} (h : wt v = 0) : v = 0 :=
  eq_zero_of_supp_eq_empty (Finset.card_eq_zero.1 h)

/-- Over `ZMod 2` a vector is determined by its support. -/
theorem eq_of_supp_eq {u v : Q → ZMod 2} (h : supp u = supp v) : u = v := by
  funext q
  have hq : u q ≠ 0 ↔ v q ≠ 0 := by
    rw [← mem_supp, ← mem_supp, h]
  rcases zmod2_cases (u q) with hu | hu <;> rcases zmod2_cases (v q) with hv | hv
  · rw [hu, hv]
  · exact absurd hu (hq.2 (by rw [hv]; decide))
  · exact absurd hv (hq.1 (by rw [hu]; decide))
  · rw [hu, hv]

/-- The support of a sum is the symmetric difference of the supports. -/
theorem mem_supp_add {u v : Q → ZMod 2} {q : Q} :
    q ∈ supp (u + v) ↔ (q ∈ supp u ∧ q ∉ supp v) ∨ (q ∉ supp u ∧ q ∈ supp v) := by
  simp only [mem_supp, Pi.add_apply]
  rcases zmod2_cases (u q) with hu | hu <;> rcases zmod2_cases (v q) with hv | hv <;>
    rw [hu, hv] <;> decide

/-- `wt (u + v) + 2 |supp u ∩ supp v| = wt u + wt v`. -/
theorem wt_add_add_two_mul_inter (u v : Q → ZMod 2) :
    wt (u + v) + 2 * (supp u ∩ supp v).card = wt u + wt v := by
  have h1 : supp (u + v) = (supp u \ supp v) ∪ (supp v \ supp u) := by
    ext q
    rw [mem_supp_add]
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h2 : Disjoint (supp u \ supp v) (supp v \ supp u) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (Finset.mem_sdiff.1 hq').2 (Finset.mem_sdiff.1 hq).1
  have h3 := Finset.card_sdiff_add_card_inter (supp u) (supp v)
  have h4 := Finset.card_sdiff_add_card_inter (supp v) (supp u)
  have h5 : supp v ∩ supp u = supp u ∩ supp v := Finset.inter_comm _ _
  rw [h5] at h4
  unfold wt
  rw [h1, Finset.card_union_of_disjoint h2]
  omega

/-- If `supp u ⊆ supp v` then `wt (v + u) + wt u = wt v`. -/
theorem wt_add_of_supp_subset {u v : Q → ZMod 2} (h : supp u ⊆ supp v) :
    wt (v + u) + wt u = wt v := by
  have h1 := wt_add_add_two_mul_inter v u
  have h2 : supp v ∩ supp u = supp u := Finset.inter_eq_right.2 h
  rw [h2] at h1
  unfold wt at *
  omega

/-! ### One sector of a CSS code -/

/-- One sector of a CSS code: `K` are the operators with zero syndrome, `S ≤ K` the
stabilizers of the same type. -/
structure Sector (Q : Type*) [Fintype Q] where
  K : Submodule (ZMod 2) (Q → ZMod 2)
  S : Submodule (ZMod 2) (Q → ZMod 2)
  S_le_K : S ≤ K

namespace Sector

variable (C : Sector Q)

/-- A nontrivial logical operator: zero syndrome, not a stabilizer. -/
def IsLogical (v : Q → ZMod 2) : Prop := v ∈ C.K ∧ v ∉ C.S

/-- A logical operator of least weight. -/
def IsMinLogical (v : Q → ZMod 2) : Prop :=
  C.IsLogical v ∧ ∀ w, C.IsLogical w → wt v ≤ wt w

/-- "No logical operator of weight at most `W`" — what an exhaustive search certifies. -/
def Excluded (W : ℕ) : Prop := ∀ v, C.IsLogical v → W < wt v

variable {C}

theorem IsLogical.add_stab {v s : Q → ZMod 2} (hv : C.IsLogical v) (hs : s ∈ C.S) :
    C.IsLogical (v + s) := by
  refine ⟨C.K.add_mem hv.1 (C.S_le_K hs), fun h => hv.2 ?_⟩
  have : v + s - s ∈ C.S := C.S.sub_mem h hs
  simpa using this

theorem IsLogical.ne_zero {v : Q → ZMod 2} (hv : C.IsLogical v) : v ≠ 0 := by
  rintro rfl
  exact hv.2 C.S.zero_mem

end Sector

/-! ### The sector attached to explicit check lists -/

/-- Indicator vector of a set of qubits. -/
def indicator (s : Finset Q) : Q → ZMod 2 := fun q => if q ∈ s then 1 else 0

/-- Parity of `v` on the set `s`. -/
def parityOn (s : Finset Q) (v : Q → ZMod 2) : ZMod 2 := ∑ q ∈ s, v q

/-- Vectors with even overlap with every row of `H`. -/
def kerOf {ι : Type*} (H : ι → Finset Q) : Submodule (ZMod 2) (Q → ZMod 2) where
  carrier := {v | ∀ i, parityOn (H i) v = 0}
  add_mem' := by
    intro a b ha hb i
    have := ha i; have := hb i
    simp only [parityOn, Pi.add_apply, Finset.sum_add_distrib] at *
    simp [*]
  zero_mem' := by intro i; simp [parityOn]
  smul_mem' := by
    intro c v hv i
    have := hv i
    simp only [parityOn, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    simp [*]

/-- The row space of `H`. -/
def rowSpace {ι : Type*} (H : ι → Finset Q) : Submodule (ZMod 2) (Q → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i => indicator (H i))

/-- The Z sector of the CSS code with X-checks `hx` and Z-checks `hz` (for the X sector
exchange the arguments).  `comm` is the commutation condition `hx · hzᵀ = 0`. -/
def Sector.ofChecks {ι κ : Type*} (hx : ι → Finset Q) (hz : κ → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0) : Sector Q where
  K := kerOf hx
  S := rowSpace hz
  S_le_K := by
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩ i
    exact comm i k

end QEDVerify
