/-
Soundness of `check23`, part 7: masks and rows as vectors of `Fin n → ZMod 2`, the rows of the
file as the families `rowsC`, `rowsS` of the sector, and their commutation.
-/
import QEDVerify.Check23Job
import QEDVerify.Minimality

namespace QEDVerify.Check23

open QEDVerify

/-! ### Bits of masks -/

theorem testBit_or_shift (a q i : ℕ) :
    (a ||| (1 <<< q)).testBit i = true ↔ a.testBit i = true ∨ i = q := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr Iff.rfl eq_comm

theorem testBit_foldl : ∀ (l : List ℕ) (a i : ℕ),
    (l.foldl (fun a q => a ||| (1 <<< q)) a).testBit i = true ↔ a.testBit i = true ∨ i ∈ l
  | [], a, i => by simp
  | q :: l, a, i => by
    rw [List.foldl_cons, testBit_foldl l, testBit_or_shift, List.mem_cons]
    tauto

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  unfold maskOf
  rw [testBit_foldl]
  simp

theorem testBit_inMaskGo (st : ByteArray) : ∀ (k a i : ℕ),
    (inMaskGo st k a).testBit i = true ↔ a.testBit i = true ∨ (i < k ∧ rd st i = 1)
  | 0, a, i => by simp [inMaskGo]
  | k + 1, a, i => by
    unfold inMaskGo
    rw [testBit_inMaskGo st k]
    by_cases hk : rd st k = 1
    · rw [if_pos (by simpa using hk), testBit_or_shift]
      constructor
      · rintro ((h | rfl) | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hk⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hik : i = k
          · exact Or.inl (Or.inr hik)
          · exact Or.inr ⟨by omega, h2⟩
    · rw [if_neg (by simpa using hk)]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · have hik : i ≠ k := fun he => hk (he ▸ h2)
          exact Or.inr ⟨by omega, h2⟩

theorem testBit_inMask (n : ℕ) (st : ByteArray) (i : ℕ) :
    (inMask n st).testBit i = true ↔ i < n ∧ rd st i = 1 := by
  unfold inMask
  rw [testBit_inMaskGo]
  simp

/-! ### Masks as vectors -/

/-- The vector whose support is the set of bits of `x` below `n`. -/
def vecOf (n : ℕ) (x : ℕ) : Fin n → ZMod 2 := fun q => if x.testBit q.val then 1 else 0

theorem vecOf_zero (n : ℕ) : vecOf n 0 = 0 := by
  funext q
  simp [vecOf]

theorem vecOf_xor (n a b : ℕ) : vecOf n (a ^^^ b) = vecOf n a + vecOf n b := by
  funext q
  show (if (a ^^^ b).testBit q.val = true then (1 : ZMod 2) else 0) =
    (if a.testBit q.val = true then (1 : ZMod 2) else 0) +
      (if b.testBit q.val = true then (1 : ZMod 2) else 0)
  rw [Nat.testBit_xor]
  cases a.testBit q.val <;> cases b.testBit q.val <;> decide

/-! ### Rows as sets -/

/-- A row as a set of qubits `Fin N`. -/
def rowSet (N : ℕ) (l : List ℕ) : Finset (Fin N) := Finset.univ.filter fun q => q.val ∈ l

theorem mem_rowSet {N : ℕ} {l : List ℕ} {q : Fin N} : q ∈ rowSet N l ↔ q.val ∈ l := by
  unfold rowSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩

theorem vecOf_maskOf (n : ℕ) (row : List ℕ) : vecOf n (maskOf row) = indicator (rowSet n row) := by
  funext q
  show (if (maskOf row).testBit q.val = true then (1 : ZMod 2) else 0) =
    if q ∈ rowSet n row then 1 else 0
  by_cases h : q.val ∈ row
  · rw [if_pos ((testBit_maskOf row q.val).2 h), if_pos (mem_rowSet.2 h)]
  · rw [if_neg (fun h' => h ((testBit_maskOf row q.val).1 h')),
      if_neg (fun h' => h (mem_rowSet.1 h'))]

/-- The number of qubits of a row (no repetition, inside the range) with a property. -/
theorem card_filter_rowSet {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ q ∈ l, q < n)
    (P : ℕ → Bool) : ((rowSet n l).filter fun q => P q.val = true).card = l.countP P := by
  have hmap : ((rowSet n l).filter fun q => P q.val = true).map Fin.valEmbedding =
      (l.filter P).toFinset := by
    ext x
    rw [Finset.mem_map, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Finset.mem_filter, mem_rowSet] at hq
      exact hq
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x, hlt x hx⟩, Finset.mem_filter.2 ⟨mem_rowSet.2 hx, hp⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup (hnd.filter _),
    List.countP_eq_length_filter]

/-- Parity of a binary vector on a set: the number of its nonzero entries there. -/
theorem parityOn_eq_card {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ZMod 2) :
    parityOn s v = ((s.filter fun q => v q ≠ 0).card : ZMod 2) := by
  unfold parityOn
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro q _
  rcases zmod2_cases (v q) with h | h <;> simp [h]

/-- Parity of a vector on a row, as a count on the list. -/
theorem parityOn_row {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ q ∈ l, q < n)
    (v : Fin n → ZMod 2) (P : ℕ → Bool) (hP : ∀ q : Fin n, v q ≠ 0 ↔ P q.val = true) :
    parityOn (rowSet n l) v = 0 ↔ l.countP P % 2 = 0 := by
  rw [parityOn_eq_card]
  have : (rowSet n l).filter (fun q => v q ≠ 0) = (rowSet n l).filter fun q => P q.val = true := by
    apply Finset.filter_congr
    intro q _
    exact hP q
  rw [this, card_filter_rowSet hnd hlt, ZMod.natCast_eq_zero_iff]
  omega

end QEDVerify.Check23
