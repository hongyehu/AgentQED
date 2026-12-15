/-
Symmetry rules, and the statement that the "without loss of generality" choices compose.

The searches follow ONE logical operator `v` and assume at the same time that
  (a) `v` has least cost (weight, then a tie-break such as first-block weight), so the
      closed-subset, stabilizer-majority and tie rules apply, and
  (b) `v` is in normal position with respect to a symmetry group (an occupied position is
      translated to the origin, the root polygon is an orbit representative, …).
`exists_isCostMin_normalized` shows that such a `v` exists provided every symmetry used
preserves the cost.  For the usual tie-break this means: the block `B` whose weight breaks
ties must be mapped to itself (`blockWt_permute`).  A symmetry that does not preserve the
tie-break (for instance one that exchanges the two blocks) may NOT be combined with it.
-/
import QEDVerify.Minimality

namespace QEDVerify

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Move a vector along a permutation of the qubits. -/
def permute (σ : Equiv.Perm Q) (v : Q → ZMod 2) : Q → ZMod 2 := fun q => v (σ.symm q)

@[simp] theorem permute_apply (σ : Equiv.Perm Q) (v : Q → ZMod 2) (q : Q) :
    permute σ v (σ q) = v q := by
  simp [permute]

@[simp] theorem permute_permute_symm (σ : Equiv.Perm Q) (v : Q → ZMod 2) :
    permute σ (permute σ.symm v) = v := by
  funext q; simp [permute]

@[simp] theorem permute_symm_permute (σ : Equiv.Perm Q) (v : Q → ZMod 2) :
    permute σ.symm (permute σ v) = v := by
  funext q; simp [permute]

theorem supp_permute (σ : Equiv.Perm Q) (v : Q → ZMod 2) :
    supp (permute σ v) = (supp v).map σ.toEmbedding := by
  ext q
  rw [Finset.mem_map_equiv]
  simp [permute]

theorem wt_permute (σ : Equiv.Perm Q) (v : Q → ZMod 2) : wt (permute σ v) = wt v := by
  unfold wt
  rw [supp_permute, Finset.card_map]

/-- A block weight is invariant under a permutation that maps the block to itself. -/
theorem blockWt_permute {σ : Equiv.Perm Q} {B : Finset Q} (hB : ∀ q, σ q ∈ B ↔ q ∈ B)
    (v : Q → ZMod 2) : Sector.blockWt B (permute σ v) = Sector.blockWt B v := by
  unfold Sector.blockWt
  have h : supp (permute σ v) ∩ B = (supp v ∩ B).map σ.toEmbedding := by
    ext q
    rw [Finset.mem_inter, supp_permute, Finset.mem_map_equiv, Finset.mem_map_equiv,
      Finset.mem_inter]
    have := hB (σ.symm q)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
  rw [h, Finset.card_map]

namespace Sector

variable {C : Sector Q}

/-- `σ` is a symmetry of the sector: it preserves zero syndrome and the stabilizer space.
(Programs check this by testing that the permuted generator sets span the same spaces.) -/
structure IsAut (C : Sector Q) (σ : Equiv.Perm Q) : Prop where
  K : ∀ v, permute σ v ∈ C.K ↔ v ∈ C.K
  S : ∀ v, permute σ v ∈ C.S ↔ v ∈ C.S

theorem IsAut.isLogical_permute {σ : Equiv.Perm Q} (hσ : C.IsAut σ) (v : Q → ZMod 2) :
    C.IsLogical (permute σ v) ↔ C.IsLogical v := by
  unfold IsLogical
  rw [hσ.K, hσ.S]

/-- A symmetry that preserves the cost maps least-cost logicals to least-cost logicals. -/
theorem IsCostMin.permute {α : Type*} [LinearOrder α] {cost : (Q → ZMod 2) → α}
    {σ : Equiv.Perm Q} (hσ : C.IsAut σ) (hcost : ∀ x, cost (permute σ x) = cost x)
    {v : Q → ZMod 2} (hv : C.IsCostMin cost v) : C.IsCostMin cost (QEDVerify.permute σ v) := by
  refine ⟨(hσ.isLogical_permute v).2 hv.1, fun w hw => ?_⟩
  have h1 : C.IsLogical (QEDVerify.permute σ.symm w) := by
    rw [← hσ.isLogical_permute, permute_permute_symm]; exact hw
  have h2 := hv.2 _ h1
  have h3 : cost (QEDVerify.permute σ.symm w) = cost w := by
    rw [← hcost (QEDVerify.permute σ.symm w), permute_permute_symm]
  rw [hcost v, ← h3]
  exact h2

/-- **The WLOG choices compose.**  Let `G` be a set of symmetries of the sector, each
preserving the cost.  Let `Good` be a normal form such that every logical can be moved
into it by some element of `G`.  If any logical exists, then there is a logical that is
simultaneously of least cost and in normal form. -/
theorem exists_isCostMin_normalized {α : Type*} [LinearOrder α] (cost : (Q → ZMod 2) → α)
    (G : Set (Equiv.Perm Q)) (hG : ∀ σ ∈ G, C.IsAut σ)
    (hcost : ∀ σ ∈ G, ∀ x, cost (permute σ x) = cost x)
    (Good : (Q → ZMod 2) → Prop)
    (hGood : ∀ v, C.IsLogical v → ∃ σ ∈ G, Good (permute σ v))
    (h : ∃ w, C.IsLogical w) : ∃ v, C.IsCostMin cost v ∧ Good v := by
  obtain ⟨v, hv⟩ := exists_isCostMin cost h
  obtain ⟨σ, hσ, hgood⟩ := hGood v hv.1
  exact ⟨_, hv.permute (hG σ hσ) (hcost σ hσ), hgood⟩

/-- The same for the lexicographic cost (weight, `ρ`), with the weight bound a search
works under: if a logical of weight at most `W` exists, the search may follow a logical
`v` with `wt v ≤ W` that is a lexicographic minimum and in normal form. -/
theorem exists_lexMin_normalized (ρ : (Q → ZMod 2) → ℕ)
    (G : Set (Equiv.Perm Q)) (hG : ∀ σ ∈ G, C.IsAut σ)
    (hρ : ∀ σ ∈ G, ∀ x, ρ (permute σ x) = ρ x)
    (Good : (Q → ZMod 2) → Prop)
    (hGood : ∀ v, C.IsLogical v → ∃ σ ∈ G, Good (permute σ v))
    {W : ℕ} (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsCostMin (lexCost ρ) v ∧ Good v ∧ wt v ≤ W := by
  obtain ⟨w, hw, hwW⟩ := h
  have hcost : ∀ σ ∈ G, ∀ x, lexCost ρ (permute σ x) = lexCost ρ x := by
    intro σ hσ x
    unfold lexCost
    rw [wt_permute, hρ σ hσ]
  obtain ⟨v, hv, hgood⟩ :=
    exists_isCostMin_normalized (lexCost ρ) G hG hcost Good hGood ⟨w, hw⟩
  exact ⟨v, hv, hgood, le_trans (hv.isMinLogical.2 w hw) hwW⟩

/-- **Sector exchange.**  If a qubit permutation carries sector `C` onto sector `D`
(zero-syndrome space onto zero-syndrome space, stabilizers onto stabilizers), an exclusion
proved for `C` holds for `D`. -/
theorem Excluded.of_exchange {C D : Sector Q} (τ : Equiv.Perm Q)
    (hK : ∀ v, permute τ v ∈ D.K ↔ v ∈ C.K) (hS : ∀ v, permute τ v ∈ D.S ↔ v ∈ C.S)
    {W : ℕ} (h : C.Excluded W) : D.Excluded W := by
  intro v hv
  have h1 : C.IsLogical (permute τ.symm v) := by
    refine ⟨?_, ?_⟩
    · rw [← hK, permute_permute_symm]; exact hv.1
    · rw [← hS, permute_permute_symm]; exact hv.2
  have h2 := h _ h1
  rw [wt_permute] at h2
  exact h2

end Sector

end QEDVerify
