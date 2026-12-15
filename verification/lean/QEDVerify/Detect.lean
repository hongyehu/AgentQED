/-
Parity-functional argument (code4, the 4D toric code).

* `card_le_wt_of_odd_on_disjoint` — a vector with odd parity on each of `N` pairwise
  disjoint sets has weight at least `N`.
* `parityOn_eq_of_check` — if the sum of two indicator vectors is a check, every
  zero-syndrome vector has the same parity on both sets.
* `card_le_wt_of_fibres` — the two combined: fibres that are pairwise disjoint and pairwise
  congruent modulo checks, with odd parity on one of them, force weight ≥ number of fibres.
* `mem_S_of_functionals_vanish` — `k` linear functionals that vanish on stabilizers and
  are dual to `k` zero-syndrome vectors detect every logical when dim K − dim S = k.
-/
import QEDVerify.Cuts

namespace QEDVerify

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

/-- A vector with odd parity on each member of a pairwise disjoint family has weight at
least the size of the family. -/
theorem card_le_wt_of_odd_on_disjoint {ι : Type*} [Fintype ι] (F : ι → Finset Q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (v : Q → ZMod 2)
    (hodd : ∀ i, parityOn (F i) v = 1) : Fintype.card ι ≤ wt v := by
  classical
  have hex : ∀ i, ∃ q, q ∈ F i ∧ v q ≠ 0 := by
    intro i
    by_contra hcon
    push_neg at hcon
    have : parityOn (F i) v = 0 := Finset.sum_eq_zero hcon
    rw [hodd i] at this
    exact one_ne_zero this
  choose f hfF hfv using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have := Finset.disjoint_left.1 (hdisj i j hne) (hfF i)
    rw [hij] at this
    exact this (hfF j)
  have hsub : Finset.univ.image f ⊆ supp v := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
    exact mem_supp.2 (hfv i)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at this
  exact this

/-- If `indicator s + indicator t` is a check, zero-syndrome vectors have equal parity on
`s` and `t`. -/
theorem parityOn_eq_of_check {K : Submodule (ZMod 2) (Q → ZMod 2)} {s t : Finset Q}
    (h : IsCheck K (indicator s + indicator t)) {v : Q → ZMod 2} (hv : v ∈ K) :
    parityOn s v = parityOn t v := by
  have h1 := h v hv
  rw [dot_add_left, dot_indicator, dot_indicator] at h1
  exact zmod2_eq_of_add_eq_zero h1

/-- **Fibre bound.**  Let the sets `F i` be pairwise disjoint and pairwise congruent modulo
checks.  A zero-syndrome vector with odd parity on one of them has weight at least the
number of sets. -/
theorem card_le_wt_of_fibres {K : Submodule (ZMod 2) (Q → ZMod 2)} {ι : Type*} [Fintype ι]
    (F : ι → Finset Q) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcong : ∀ i j, IsCheck K (indicator (F i) + indicator (F j)))
    {v : Q → ZMod 2} (hv : v ∈ K) (i₀ : ι) (hodd : parityOn (F i₀) v = 1) :
    Fintype.card ι ≤ wt v :=
  card_le_wt_of_odd_on_disjoint F hdisj v
    (fun i => by rw [parityOn_eq_of_check (hcong i i₀) hv]; exact hodd)

/-- **Functionals detect every logical.**  Let `φ 0, …, φ (k-1)` be linear functionals
vanishing on the stabilizers, and `z 0, …, z (k-1)` zero-syndrome vectors with
`φ i (z j) = δ i j`.  If `dim K = dim S + k`, then a zero-syndrome vector on which every
`φ i` vanishes is a stabilizer. -/
theorem mem_S_of_functionals_vanish (C : Sector Q) {k : ℕ}
    (φ : Fin k → (Q → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hS : ∀ i, ∀ s ∈ C.S, φ i s = 0)
    (z : Fin k → Q → ZMod 2) (hz : ∀ j, z j ∈ C.K)
    (hpair : ∀ i j, φ i (z j) = if i = j then 1 else 0)
    (hdim : Module.finrank (ZMod 2) C.K = Module.finrank (ZMod 2) C.S + k)
    {v : Q → ZMod 2} (hv : v ∈ C.K) (h0 : ∀ i, φ i v = 0) : v ∈ C.S := by
  -- Φ : K → (Fin k → ZMod 2)
  let Φ : C.K →ₗ[ZMod 2] (Fin k → ZMod 2) := LinearMap.pi fun i => (φ i).comp C.K.subtype
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ j, y j • (⟨z j, hz j⟩ : C.K), ?_⟩
    funext i
    simp only [Φ, map_sum, map_smul, LinearMap.pi_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpair]
    simp
  have hrange : Module.finrank (ZMod 2) (LinearMap.range Φ) = k := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top]
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  -- S, viewed inside K
  let S' : Submodule (ZMod 2) C.K := Submodule.comap C.K.subtype C.S
  have hS'le : S' ≤ LinearMap.ker Φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext i
    exact hS i _ hx
  have hS'dim : Module.finrank (ZMod 2) S' = Module.finrank (ZMod 2) C.S :=
    (Submodule.comapSubtypeEquivOfLe C.S_le_K).finrank_eq
  have heq : S' = LinearMap.ker Φ :=
    Submodule.eq_of_le_of_finrank_eq hS'le (by omega)
  have hmem : (⟨v, hv⟩ : C.K) ∈ LinearMap.ker Φ := by
    rw [LinearMap.mem_ker]
    funext i
    exact h0 i
  rw [← heq] at hmem
  exact hmem

end QEDVerify
