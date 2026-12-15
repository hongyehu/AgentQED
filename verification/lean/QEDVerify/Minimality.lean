/-
Rules that hold for a logical operator of least weight (or least cost).

* `IsMinLogical.eq_zero_or_eq_of_supp_subset` — "stop at a closed subset": a minimum
  logical contains no nonempty proper zero-syndrome subset.
* `IsMinLogical.two_mul_inter_le` — "stabilizer majority": a minimum logical meets a
  stabilizer in at most half of the stabilizer.
* `IsCostMin.*` — the same with a tie-break (weight first, then a secondary weight such as
  the weight on the first block), which is what the searches actually use.
-/
import QEDVerify.Basic

namespace QEDVerify

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q}

namespace Sector

/-- **Closed-subset rule.**  If `v` is a minimum-weight logical and `u` has zero syndrome
with `supp u ⊆ supp v`, then `u = 0` or `u = v`.  Hence a search that follows a minimum
logical may stop a branch as soon as the partial support is a nonempty closed set: it is
then the whole operator. -/
theorem IsMinLogical.eq_zero_or_eq_of_supp_subset {v u : Q → ZMod 2}
    (hv : C.IsMinLogical v) (hu : u ∈ C.K) (hsub : supp u ⊆ supp v) : u = 0 ∨ u = v := by
  have hw := wt_add_of_supp_subset hsub
  by_cases hS : u ∈ C.S
  · left
    have h1 : C.IsLogical (v + u) := hv.1.add_stab hS
    have h2 := hv.2 _ h1
    exact eq_zero_of_wt_eq_zero (by omega)
  · right
    have h2 := hv.2 u ⟨hu, hS⟩
    have h3 : supp u = supp v :=
      Finset.eq_of_subset_of_card_le hsub (by unfold wt at h2; exact h2)
    exact eq_of_supp_eq h3

/-- **Stabilizer-majority rule.**  A minimum-weight logical `v` meets every stabilizer `s`
in at most half of its support: otherwise `v + s` is a lighter logical. -/
theorem IsMinLogical.two_mul_inter_le {v s : Q → ZMod 2}
    (hv : C.IsMinLogical v) (hs : s ∈ C.S) : 2 * (supp v ∩ supp s).card ≤ wt s := by
  have h1 := hv.2 _ (hv.1.add_stab hs)
  have h2 := wt_add_add_two_mul_inter v s
  omega

/-! ### Minimum with respect to a cost (weight with a tie-break) -/

/-- A logical of least cost, for a cost with values in a linear order. -/
def IsCostMin {α : Type*} [LinearOrder α] (C : Sector Q) (cost : (Q → ZMod 2) → α)
    (v : Q → ZMod 2) : Prop :=
  C.IsLogical v ∧ ∀ w, C.IsLogical w → cost v ≤ cost w

/-- If a logical exists, a logical of least cost exists. -/
theorem exists_isCostMin {α : Type*} [LinearOrder α] (cost : (Q → ZMod 2) → α)
    (h : ∃ w, C.IsLogical w) : ∃ v, C.IsCostMin cost v := by
  classical
  obtain ⟨w, hw⟩ := h
  have hne : (Finset.univ.filter fun x => C.IsLogical x).Nonempty :=
    ⟨w, by simp [hw]⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ cost hne
  refine ⟨v, (Finset.mem_filter.1 hv).2, fun x hx => hmin x ?_⟩
  simp [hx]

/-- **Flip rule.**  Adding a stabilizer to a cost-minimal logical cannot lower the cost. -/
theorem IsCostMin.le_add_stab {α : Type*} [LinearOrder α] {cost : (Q → ZMod 2) → α}
    {v s : Q → ZMod 2} (hv : C.IsCostMin cost v) (hs : s ∈ C.S) : cost v ≤ cost (v + s) :=
  hv.2 _ (hv.1.add_stab hs)

/-- The cost "weight, then a secondary quantity `ρ`", ordered lexicographically. -/
def lexCost (ρ : (Q → ZMod 2) → ℕ) (v : Q → ZMod 2) : ℕ ×ₗ ℕ := toLex (wt v, ρ v)

theorem lexCost_le_iff {ρ : (Q → ZMod 2) → ℕ} {v w : Q → ZMod 2} :
    lexCost ρ v ≤ lexCost ρ w ↔ wt v < wt w ∨ (wt v = wt w ∧ ρ v ≤ ρ w) := by
  unfold lexCost
  rw [Prod.Lex.toLex_le_toLex]

/-- A lexicographic minimum is in particular a minimum-weight logical, so every rule for
minimum-weight logicals applies to it. -/
theorem IsCostMin.isMinLogical {ρ : (Q → ZMod 2) → ℕ} {v : Q → ZMod 2}
    (hv : C.IsCostMin (lexCost ρ) v) : C.IsMinLogical v := by
  refine ⟨hv.1, fun w hw => ?_⟩
  rcases lexCost_le_iff.1 (hv.2 w hw) with h | ⟨h, _⟩ <;> omega

/-- **Tie rule.**  For a lexicographic minimum `v` and a stabilizer `s` meeting `v` in
exactly half of `s` (so `v + s` has the same weight), the secondary quantity cannot
decrease. -/
theorem IsCostMin.secondary_le_of_tie {ρ : (Q → ZMod 2) → ℕ} {v s : Q → ZMod 2}
    (hv : C.IsCostMin (lexCost ρ) v) (hs : s ∈ C.S)
    (htie : 2 * (supp v ∩ supp s).card = wt s) : ρ v ≤ ρ (v + s) := by
  have h2 := wt_add_add_two_mul_inter v s
  rcases lexCost_le_iff.1 (hv.le_add_stab hs) with h | ⟨_, h⟩
  · omega
  · exact h

/-- Weight on a block `B` of qubits — the usual secondary quantity ("first-half weight",
"U-weight"). -/
def blockWt (B : Finset Q) (v : Q → ZMod 2) : ℕ := (supp v ∩ B).card

theorem blockWt_add_add_two_mul_inter (B : Finset Q) (u v : Q → ZMod 2) :
    blockWt B (u + v) + 2 * (supp u ∩ supp v ∩ B).card = blockWt B u + blockWt B v := by
  have h1 : supp (u + v) ∩ B = ((supp u ∩ B) \ (supp v ∩ B)) ∪ ((supp v ∩ B) \ (supp u ∩ B)) := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, mem_supp_add]
    tauto
  have h2 : Disjoint ((supp u ∩ B) \ (supp v ∩ B)) ((supp v ∩ B) \ (supp u ∩ B)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (Finset.mem_sdiff.1 hq').2 (Finset.mem_sdiff.1 hq).1
  have h3 := Finset.card_sdiff_add_card_inter (supp u ∩ B) (supp v ∩ B)
  have h4 := Finset.card_sdiff_add_card_inter (supp v ∩ B) (supp u ∩ B)
  have h5 : (supp v ∩ B) ∩ (supp u ∩ B) = supp u ∩ supp v ∩ B := by
    ext q; simp only [Finset.mem_inter]; tauto
  have h6 : (supp u ∩ B) ∩ (supp v ∩ B) = supp u ∩ supp v ∩ B := by
    ext q; simp only [Finset.mem_inter]; tauto
  rw [h5] at h4
  rw [h6] at h3
  unfold blockWt
  rw [h1, Finset.card_union_of_disjoint h2]
  omega

/-- **Tie rule for a block weight.**  If `v` minimises (weight, weight on `B`) and the
stabilizer `s` meets `v` in exactly half of `s`, then inside `B` it meets `v` in at most
half of `s ∩ B`.  A search may therefore discard a partial support that already exceeds
this. -/
theorem IsCostMin.block_tie {B : Finset Q} {v s : Q → ZMod 2}
    (hv : C.IsCostMin (lexCost (blockWt B)) v) (hs : s ∈ C.S)
    (htie : 2 * (supp v ∩ supp s).card = wt s) :
    2 * (supp v ∩ supp s ∩ B).card ≤ blockWt B s := by
  have h1 := hv.secondary_le_of_tie hs htie
  have h2 := blockWt_add_add_two_mul_inter B v s
  omega

end Sector

end QEDVerify
