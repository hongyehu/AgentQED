/-
Check21: the evaluation-code lemma in the form the checker uses, for supports of at most 28
qubits (at most 14 events): there are two affine functions with independent gradients such that
at most three events lie in rows where they are not both zero; two such events lie in rows of the
same value, three lie in three rows of pairwise different values.
-/
import QEDVerify.Code21

namespace QEDVerify.Check21

open Finset QEDVerify.Code21

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem flat_shape (prim : τ → Finset Q) (hpart : ∀ q, ∃! t, q ∈ prim t)
    (lam : τ → Fin 11 → ZMod 2) (L : Finset Q)
    (hL : ∀ t, Even (L ∩ prim t).card) (hne : L.Nonempty) (hW : L.card ≤ 28) :
    ∃ (a₁ a₂ : Fin 11 → ZMod 2) (c₁ c₂ : ZMod 2), a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂ ∧
      ∃ (coset : τ → ZMod 2 × ZMod 2) (m : τ → ℕ) (out : Finset τ),
      (∀ t, coset t = (aff a₁ c₁ (lam t), aff a₂ c₂ (lam t))) ∧
      (∀ t, m t = (L ∩ prim t).card / 2) ∧
      out = (univ.filter fun t => coset t ≠ 0 ∧ 0 < m t) ∧
      ((∑ t ∈ out, m t ≤ 1) ∨
      (∑ t ∈ out, m t = 2 ∧ ∀ t ∈ out, ∀ t' ∈ out, coset t = coset t') ∨
      (∑ t ∈ out, m t = 3 ∧ out.card = 3 ∧ ∀ t ∈ out, ∀ t' ∈ out, coset t = coset t' → t = t')) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : τ → ℕ, ∀ t, m t = (L ∩ prim t).card / 2 := ⟨_, fun _ => rfl⟩
  have hm2 : ∀ t, 2 * m t = (L ∩ prim t).card := by
    intro t
    obtain ⟨a, ha⟩ := hL t
    rw [hm]
    omega
  have hsum : 2 * ∑ t, m t = L.card := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun t _ => hm2 t), sum_card_inter_prim prim hpart L]
  have hK1 : 1 ≤ ∑ t, m t := by
    have h0 := Finset.card_pos.2 hne
    omega
  have hK14 : ∑ t, m t ≤ 14 := by omega
  obtain ⟨ev, hev⟩ := exists_enumeration m
  obtain ⟨a₁, a₂, c₁, c₂, g1, g2, g12, hpat⟩ :=
    evaluation_code_lemma hK1 (by omega) (fun i => lam (ev i))
  obtain ⟨coset, hcoset⟩ : ∃ coset : τ → ZMod 2 × ZMod 2,
      ∀ t, coset t = (aff a₁ c₁ (lam t), aff a₂ c₂ (lam t)) := ⟨_, fun _ => rfl⟩
  refine ⟨a₁, a₂, c₁, c₂, g1, g2, g12, coset, m, _, hcoset, hm, rfl, ?_⟩
  have hc : (fun e => (aff a₁ c₁ (lam (ev e)), aff a₂ c₂ (lam (ev e))))
      = fun e => coset (ev e) := by
    funext e
    rw [hcoset]
  rw [hc] at hpat
  simp only [FlatPattern] at hpat
  obtain ⟨Out, hOut⟩ : ∃ Out : Finset (Fin (∑ t, m t)),
      Out = univ.filter fun e => coset (ev e) ≠ 0 := ⟨_, rfl⟩
  rw [← hOut] at hpat
  have hpos : ∀ t, 0 < m t ↔ ∃ i, ev i = t := by
    intro t
    rw [← hev t, Finset.card_pos]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hOutRows : (univ.filter fun t => coset t ≠ 0 ∧ 0 < m t) = Out.image ev := by
    ext t
    rw [hOut]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := (hpos t).1 h2
      exact ⟨i, by rw [hi]; exact h1, hi⟩
    · rintro ⟨i, h1, hi⟩
      rw [hi] at h1
      exact ⟨h1, (hpos t).2 ⟨i, hi⟩⟩
  have hSum : ∑ t ∈ Out.image ev, m t = Out.card := by
    rw [Finset.card_eq_sum_card_image ev Out]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← hev t]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.1 ht
      rw [hOut, Finset.mem_filter] at hj
      refine ⟨?_, hi⟩
      rw [hOut, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hi, ← hjt]
      exact hj.2
    · exact fun hi => hi.2
  rw [hOutRows, hSum]
  rcases hpat with h1 | h2 | ⟨h3, h3'⟩ | ⟨h4, h4', -⟩ | ⟨h5, -⟩ | ⟨h6, -⟩
  · left; rw [h1]; simp
  · left; rw [h2]
  · refine Or.inr (Or.inl ⟨h3, ?_⟩)
    intro t ht t' ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht'
    exact h3' i hi j hj
  · have hinjOn : Set.InjOn ev (Out : Set (Fin (∑ t, m t))) := by
      intro i hi j hj hij
      exact h4' i hi j hj (by rw [hij])
    refine Or.inr (Or.inr ⟨h4, by rw [Finset.card_image_of_injOn hinjOn]; exact h4, ?_⟩)
    intro t ht t' ht' htt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht'
    rw [h4' i hi j hj htt]
  · omega
  · omega

end QEDVerify.Check21
