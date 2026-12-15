/-
Decomposition rule (slice methods, code8 and code9).

If a zero-syndrome operator is a sum of zero-syndrome pieces with pairwise disjoint
supports (for example the slices of an operator supported on one side of a product,
whose syndromes live on disjoint sets of checks), and the sum is a nontrivial logical,
then one of the pieces is already a nontrivial logical, of no greater weight.  So the
lightest logical of that shape is found by searching single pieces.
-/
import QEDVerify.Basic

namespace QEDVerify

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q}

/-- If a sum of zero-syndrome pieces is a logical, some piece is a logical. -/
theorem Sector.exists_logical_summand {ι : Type*} (s : Finset ι) (p : ι → Q → ZMod 2)
    (hp : ∀ i ∈ s, p i ∈ C.K) (hv : C.IsLogical (∑ i ∈ s, p i)) :
    ∃ i ∈ s, C.IsLogical (p i) := by
  by_contra hcon
  apply hv.2
  apply Submodule.sum_mem
  intro i hi
  by_contra hS
  exact hcon ⟨i, hi, hp i hi, hS⟩

/-- A piece of a sum with pairwise disjoint supports is contained in the sum. -/
theorem supp_subset_supp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → Q → ZMod 2)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (supp (p i)) (supp (p j)))
    {i : ι} (hi : i ∈ s) : supp (p i) ⊆ supp (∑ j ∈ s, p j) := by
  intro q hq
  rw [mem_supp, Finset.sum_apply]
  have h : ∑ j ∈ s, p j q = p i q := by
    apply Finset.sum_eq_single_of_mem i hi
    intro j hj hji
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i hi j hj (Ne.symm hji)) hq (mem_supp.2 hne)
  rw [h]
  exact mem_supp.1 hq

/-- **Piece rule.**  A logical that is a sum of zero-syndrome pieces with pairwise disjoint
supports contains a logical piece of weight at most its own. -/
theorem Sector.exists_logical_piece {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → Q → ZMod 2) (hp : ∀ i ∈ s, p i ∈ C.K)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (supp (p i)) (supp (p j)))
    (hv : C.IsLogical (∑ i ∈ s, p i)) :
    ∃ i ∈ s, C.IsLogical (p i) ∧ wt (p i) ≤ wt (∑ j ∈ s, p j) := by
  obtain ⟨i, hi, hlog⟩ := Sector.exists_logical_summand s p hp hv
  exact ⟨i, hi, hlog, Finset.card_le_card (supp_subset_supp_sum s p hdisj hi)⟩

end QEDVerify
