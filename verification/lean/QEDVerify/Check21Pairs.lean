/-
Check21: the support of a word that meets every primary row evenly splits into pairs inside rows;
evenness from zero syndrome; rotation of the row indices.
-/
import QEDVerify.Check21Chars
import QEDVerify.Check21Flat

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

/-- Parity of `v` on a set is the parity of the number of its qubits in the support. -/
theorem parityOn_eq_card {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ZMod 2) :
    parityOn s v = ((s ∩ supp v).card : ZMod 2) := by
  unfold parityOn
  rw [← Finset.sum_filter_add_sum_filter_not s (fun q => v q ≠ 0)]
  have h1 : ∑ q ∈ s.filter (fun q => ¬ v q ≠ 0), v q = 0 := by
    apply Finset.sum_eq_zero; intro q hq
    have := (Finset.mem_filter.1 hq).2
    push_neg at this; exact this
  have h2 : ∑ q ∈ s.filter (fun q => v q ≠ 0), v q = ∑ q ∈ s.filter (fun q => v q ≠ 0), (1 : ZMod 2) := by
    apply Finset.sum_congr rfl; intro q hq
    exact zmod2_ne_zero.1 (Finset.mem_filter.1 hq).2
  rw [h1, add_zero, h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext q; simp [supp]

theorem even_card_of_parity {n : ℕ} {s : Finset (Fin n)} {v : Fin n → ZMod 2}
    (h : parityOn s v = 0) : Even (s ∩ supp v).card := by
  rw [parityOn_eq_card, ZMod.natCast_eq_zero_iff_even] at h
  exact h

/-- **Pairs.**  A set of qubits that meets every primary row evenly is a disjoint union of pairs of
qubits, each pair inside one row. -/
theorem exists_pairs {n P : ℕ} (rowOf : ℕ → ℕ) (prim : ℕ → Finset (Fin n))
    (hrow : ∀ q : Fin n, rowOf q.val < P ∧ q ∈ prim (rowOf q.val))
    (huniq : ∀ (q : Fin n) t, t < P → q ∈ prim t → rowOf q.val = t) :
    ∀ (N : ℕ) (O : Finset (Fin n)), O.card ≤ N → (∀ t, t < P → Even (O ∩ prim t).card) →
      ∃ E : List (ℕ × ℕ), (evQ E).Nodup ∧ (∀ x, x ∈ evQ E ↔ ∃ q ∈ O, q.val = x) ∧
        (∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 < n ∧ e.2 < n ∧ rowOf e.1 = rowOf e.2) ∧
        2 * E.length = O.card := by
  intro N
  induction N with
  | zero =>
    intro O hO _
    have : O = ∅ := Finset.card_eq_zero.1 (by omega)
    subst this
    exact ⟨[], List.nodup_nil, by simp [evQ], by simp, by simp⟩
  | succ N ih =>
    intro O hO hev
    by_cases hemp : O = ∅
    · subst hemp
      exact ⟨[], List.nodup_nil, by simp [evQ], by simp, by simp⟩
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hemp
    obtain ⟨hlt, hmem⟩ := hrow q
    set t := rowOf q.val with ht
    have hqt : q ∈ O ∩ prim t := Finset.mem_inter.2 ⟨hq, hmem⟩
    have h2 : 2 ≤ (O ∩ prim t).card := by
      obtain ⟨k, hk⟩ := hev t hlt
      have := Finset.card_pos.2 ⟨q, hqt⟩
      omega
    obtain ⟨q', hq', hne⟩ : ∃ q' ∈ O ∩ prim t, q' ≠ q := by
      by_contra hc
      push_neg at hc
      have hsub : O ∩ prim t ⊆ {q} := fun x hx => Finset.mem_singleton.2 (hc x hx)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    obtain ⟨hq'O, hq't⟩ := Finset.mem_inter.1 hq'
    set O' := (O.erase q).erase q' with hO'
    have hcard : O'.card + 2 = O.card := by
      rw [hO', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hq'O⟩),
        Finset.card_erase_of_mem hq]
      have := Finset.card_le_card (Finset.inter_subset_left : O ∩ prim t ⊆ O)
      omega
    have hev' : ∀ t', t' < P → Even (O' ∩ prim t').card := by
      intro t' ht'
      by_cases htt : t' = t
      · subst htt
        have h1 : O' ∩ prim (rowOf q.val) = ((O ∩ prim (rowOf q.val)).erase q).erase q' := by
          ext x; simp only [hO', Finset.mem_inter, Finset.mem_erase]; tauto
        rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hq'⟩),
          Finset.card_erase_of_mem hqt]
        obtain ⟨k, hk⟩ := hev _ ht'
        exact ⟨k - 1, by omega⟩
      · have h1 : O' ∩ prim t' = O ∩ prim t' := by
          ext x
          simp only [hO', Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, _, hx⟩, hx'⟩; exact ⟨hx, hx'⟩
          · rintro ⟨hx, hx'⟩
            refine ⟨⟨?_, ?_, hx⟩, hx'⟩
            · rintro rfl
              exact htt ((huniq x t' ht' hx').symm.trans (huniq x t hlt hq't))
            · rintro rfl
              exact htt ((huniq x t' ht' hx').symm.trans ht.symm)
        rw [h1]; exact hev t' ht'
    obtain ⟨E', hnd, hmemE, hE, hlen⟩ := ih O' (by omega) hev'
    refine ⟨(q.val, q'.val) :: E', ?_, ?_, ?_, ?_⟩
    · show (q.val :: q'.val :: evQ E').Nodup
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd⟩⟩
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact hne (Fin.ext h).symm
        · obtain ⟨x, hx, hxq⟩ := (hmemE _).1 h
          have : x = q := Fin.ext hxq
          rw [this, hO'] at hx
          exact (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1 rfl
      · intro h
        obtain ⟨x, hx, hxq⟩ := (hmemE _).1 h
        have : x = q' := Fin.ext hxq
        rw [this, hO'] at hx
        exact (Finset.mem_erase.1 hx).1 rfl
    · intro x
      show x ∈ q.val :: q'.val :: evQ E' ↔ _
      rw [List.mem_cons, List.mem_cons, hmemE]
      constructor
      · rintro (rfl | rfl | ⟨y, hy, rfl⟩)
        · exact ⟨q, hq, rfl⟩
        · exact ⟨q', hq'O, rfl⟩
        · exact ⟨y, (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        by_cases h1 : y = q
        · left; rw [h1]
        · by_cases h2 : y = q'
          · right; left; rw [h2]
          · right; right
            exact ⟨y, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hy⟩⟩, rfl⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨fun h => hne (Fin.ext h).symm, q.isLt, q'.isLt, ?_⟩
        show rowOf q.val = rowOf q'.val
        rw [← ht, huniq q' t hlt hq't]
      · exact hE e he
    · show 2 * (E'.length + 1) = O.card
      omega

/-- Rotation of the indices `t ↦ (t + j) % P` is a bijection of `Fin P`. -/
noncomputable def rotFin (P j : ℕ) (hP : 0 < P) : Equiv.Perm (Fin P) :=
  Equiv.ofBijective (fun t => ⟨(t.val + j) % P, Nat.mod_lt _ hP⟩) (by
    apply Finite.injective_iff_bijective.1
    intro a b h
    have h' : (a.val + j) % P = (b.val + j) % P := congrArg Fin.val h
    have := Nat.ModEq.add_right_cancel' j h'
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this a.isLt b.isLt))

end QEDVerify.Check21
