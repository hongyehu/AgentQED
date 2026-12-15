/-
Check21: characters, rotations, and the stored planes (C21-R5, C21-R8 in the form the checker uses).
-/
import QEDVerify.Check21Shift
import QEDVerify.Code21

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

/-! ### Bits of characters and rotations -/

theorem testBit_chrOf (lam : Array ℕ) (a t : ℕ) :
    (chrOf lam a).testBit t = (decide (t < lam.size) && par11 (a &&& lam.getD t 0)) := by
  have gen : ∀ k, ((List.range k).foldl (fun acc t =>
      if par11 (a &&& lam.getD t 0) then acc ||| (1 <<< t) else acc) 0).testBit t =
      (decide (t < k) && par11 (a &&& lam.getD t 0)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hp
      · rw [Nat.testBit_or, ih, testBit_one_shl]
        by_cases htk : t = k
        · subst htk; rw [hp]; simp
        · have : decide (t < k + 1) = decide (t < k) := by
            apply decide_eq_decide.2; omega
          rw [this, decide_eq_false htk, Bool.or_false]
      · rw [ih]
        by_cases htk : t = k
        · subst htk
          rw [Bool.not_eq_true] at hp
          rw [hp]; simp
        · have : decide (t < k + 1) = decide (t < k) := by
            apply decide_eq_decide.2; omega
          rw [this]
  exact gen lam.size

theorem chrOf_lt (lam : Array ℕ) (a : ℕ) : chrOf lam a < 2 ^ lam.size := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_chrOf, decide_eq_false (by omega), Bool.false_and]

theorem testBit_rotR {P j x t : ℕ} (hj : j < P) (hx : x < 2 ^ P) (ht : t < P) :
    (rotR P j x).testBit t = x.testBit ((t + j) % P) := by
  unfold rotR
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  by_cases h : t + j < P
  · rw [Nat.mod_eq_of_lt h, decide_eq_false (show ¬ t ≥ P - j by omega), Bool.false_and,
      Bool.false_and, Bool.or_false, Nat.add_comm]
  · have h1 : x.testBit (j + t) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : (t + j) % P = t - (P - j) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, Bool.false_or, decide_eq_true (show t ≥ P - j by omega), decide_eq_true ht,
      Bool.true_and, Bool.and_true, h2]

/-! ### Parity of 11 bits as a sum -/

theorem bz_par11 (x : ℕ) : bz (par11 x) = ∑ i : Fin 11, bz (x.testBit i.val) := by
  have gen : ∀ k, bz ((List.range k).foldl (fun acc i => acc ^^ x.testBit i) false) =
      ∑ i ∈ Finset.range k, bz (x.testBit i) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, bz_xor, ih,
        Finset.sum_range_succ]
  unfold par11
  rw [gen, Fin.sum_univ_eq_sum_range (fun i => bz (x.testBit i)) 11]

theorem bz_and (p q : Bool) : bz (p && q) = bz p * bz q := by
  cases p <;> cases q <;> decide

/-! ### Functionals as numbers -/

/-- A functional `F₂¹¹ → F₂` as the number with its coefficients as bits. -/
def vecNat (a : Fin 11 → ZMod 2) : ℕ → ℕ
  | 0 => 0
  | k + 1 => vecNat a k ||| (if h : k < 11 then (if a ⟨k, h⟩ ≠ 0 then 1 <<< k else 0) else 0)

theorem testBit_vecNat (a : Fin 11 → ZMod 2) : ∀ k i, (vecNat a k).testBit i =
    (decide (i < k) && (if h : i < 11 then decide (a ⟨i, h⟩ ≠ 0) else false)) := by
  intro k
  induction k with
  | zero => intro i; simp [vecNat]
  | succ k ih =>
    intro i
    show (vecNat a k ||| (if h : k < 11 then (if a ⟨k, h⟩ ≠ 0 then 1 <<< k else 0) else 0)).testBit i = _
    rw [Nat.testBit_or, ih]
    by_cases hik : i = k
    · subst hik
      by_cases h11 : i < 11
      · rw [dif_pos h11, dif_pos h11]
        by_cases ha : a ⟨i, h11⟩ ≠ 0
        · rw [if_pos ha, testBit_one_shl]; simp [ha]
        · rw [if_neg ha]; simp [ha]
      · rw [dif_neg h11, dif_neg h11]; simp
    · have h1 : (if h : k < 11 then (if a ⟨k, h⟩ ≠ 0 then 1 <<< k else 0) else 0).testBit i = false := by
        split_ifs
        · rw [testBit_one_shl]; exact decide_eq_false hik
        · exact Nat.zero_testBit i
        · exact Nat.zero_testBit i
      rw [h1, Bool.or_false]
      have : decide (i < k + 1) = decide (i < k) := by apply decide_eq_decide.2; omega
      rw [this]

theorem vecNat_lt (a : Fin 11 → ZMod 2) : vecNat a 11 < 2048 := by
  apply Nat.lt_pow_two_of_testBit (n := 11) _ (fun i hi => by
    rw [testBit_vecNat, decide_eq_false (by omega), Bool.false_and])

theorem vecNat_bit (a : Fin 11 → ZMod 2) (i : Fin 11) :
    (vecNat a 11).testBit i.val = decide (a i ≠ 0) := by
  rw [testBit_vecNat, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]

theorem vecNat_inj {a b : Fin 11 → ZMod 2} (h : vecNat a 11 = vecNat b 11) : a = b := by
  funext i
  have := congrArg (fun x => x.testBit i.val) h
  simp only [vecNat_bit] at this
  have h' : (a i = 0 ↔ b i = 0) := by simpa using this
  rcases zmod2_cases (a i) with ha | ha <;> rcases zmod2_cases (b i) with hb | hb <;>
    simp_all

theorem vecNat_ne_zero {a : Fin 11 → ZMod 2} (h : a ≠ 0) : vecNat a 11 ≠ 0 := by
  intro h0
  apply h
  apply vecNat_inj
  rw [h0]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit, testBit_vecNat]
  by_cases hi : i < 11
  · rw [dif_pos hi]; simp
  · simp [hi]

/-- The value of an affine function at a label, from the character. -/
theorem aff_bit (a : Fin 11 → ZMod 2) (c : ZMod 2) (l : ℕ) :
    Code21.aff a c (fun i => bz (l.testBit i.val)) = bz (par11 (vecNat a 11 &&& l)) + c := by
  unfold Code21.aff
  rw [bz_par11]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_and, bz_and, vecNat_bit]
  rcases zmod2_cases (a i) with ha | ha
  · rw [ha]; simp [bz]
  · rw [ha]; simp [bz]

/-! ### The six bases of a plane -/

/-- If `x`, `y` are two different elements of `{w₁, w₂, w₁ ⊕ w₂}`, the bit pair `(x, y)` is a
bijective function of the bit pair `(w₁, w₂)`. -/
theorem plane_basis {x y w1 w2 : ℕ} (hx : x = w1 ∨ x = w2 ∨ x = w1 ^^^ w2)
    (hy : y = w1 ∨ y = w2 ∨ y = w1 ^^^ w2) (hxy : x ≠ y) :
    ∃ F : Bool × Bool → Bool × Bool, Function.Injective F ∧
      ∀ t, (x.testBit t, y.testBit t) = F (w1.testBit t, w2.testBit t) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨fun p => (p.1, p.2), by decide, fun t => rfl⟩
  · exact ⟨fun p => (p.1, p.1 ^^ p.2), by decide, fun t => by rw [Nat.testBit_xor]⟩
  · exact ⟨fun p => (p.2, p.1), by decide, fun t => rfl⟩
  · exact absurd rfl hxy
  · exact ⟨fun p => (p.2, p.1 ^^ p.2), by decide, fun t => by rw [Nat.testBit_xor]⟩
  · exact ⟨fun p => (p.1 ^^ p.2, p.1), by decide, fun t => by rw [Nat.testBit_xor]⟩
  · exact ⟨fun p => (p.1 ^^ p.2, p.2), by decide, fun t => by rw [Nat.testBit_xor]⟩
  · exact absurd rfl hxy

theorem colorOf_eq_iff (w1 w2 t t' : ℕ) :
    colorOf w1 w2 t = colorOf w1 w2 t' ↔ (w1.testBit t, w2.testBit t) = (w1.testBit t', w2.testBit t') := by
  unfold colorOf
  cases w1.testBit t <;> cases w2.testBit t <;> cases w1.testBit t' <;> cases w2.testBit t' <;> simp

/-- With such a basis, the rows where `(x, y)` takes a given value are the rows of one colour, and
`(x, y)` separates rows exactly as the colour does. -/
theorem plane_colour {x y w1 w2 : ℕ} (hx : x = w1 ∨ x = w2 ∨ x = w1 ^^^ w2)
    (hy : y = w1 ∨ y = w2 ∨ y = w1 ^^^ w2) (hxy : x ≠ y) (c : Bool × Bool) :
    (∃ d, d < 4 ∧ ∀ t, ((x.testBit t, y.testBit t) = c ↔ colorOf w1 w2 t = d)) ∧
    ∀ t t', ((x.testBit t, y.testBit t) = (x.testBit t', y.testBit t') ↔
      colorOf w1 w2 t = colorOf w1 w2 t') := by
  obtain ⟨F, hF, hxyF⟩ := plane_basis hx hy hxy
  have hsurj : Function.Surjective F := Finite.injective_iff_surjective.1 hF
  obtain ⟨⟨a0, b0⟩, hab⟩ := hsurj c
  refine ⟨⟨(if a0 then 1 else 0) + (if b0 then 2 else 0), by split_ifs <;> omega, fun t => ?_⟩,
    fun t t' => ?_⟩
  · rw [hxyF, ← hab]
    constructor
    · intro h
      have := hF h
      simp only [Prod.mk.injEq] at this
      unfold colorOf; rw [this.1, this.2]
    · intro h
      congr 1
      unfold colorOf at h
      cases ha : w1.testBit t <;> cases hb : w2.testBit t <;> cases a0 <;> cases b0 <;>
        rw [ha, hb] at h <;> simp_all
  · rw [hxyF, hxyF, colorOf_eq_iff]
    exact hF.eq_iff

/-! ### The test of the stored planes -/

theorem planes_find {p : Prep} (h : planesOK p = true) {a1 a2 : ℕ} (h1 : a1 < 2048) (h2 : a2 < 2048)
    (h0 : a1 ≠ 0) (h12 : a1 < a2) :
    ∃ pl j, okPair p.P p.chars p.planes a1 a2 pl j = true := by
  have h3 := allR_iff.1 h a1 h1
  rw [Bool.or_eq_true, beq_iff_eq] at h3
  rcases h3 with h3 | h3
  · exact absurd h3 h0
  have h4 := allR_iff.1 h3 a2 h2
  rw [Bool.or_eq_true] at h4
  rcases h4 with h4 | h4
  · simp at h4; omega
  cases hfind : p.finder.get? (key2 a1 a2) with
  | none => rw [hfind] at h4; simp at h4
  | some x => rw [hfind] at h4; exact ⟨x.1, x.2, h4⟩

theorem okPair_parts {P : ℕ} {chars : Array ℕ} {planes : Array (ℕ × ℕ)} {a1 a2 pl j : ℕ}
    (h : okPair P chars planes a1 a2 pl j = true) :
    j < P ∧
    (rotR P j (chars.getD a1 0) = chars.getD (planes.getD pl (0, 0)).1 0 ∨
      rotR P j (chars.getD a1 0) = chars.getD (planes.getD pl (0, 0)).2 0 ∨
      rotR P j (chars.getD a1 0) =
        chars.getD (planes.getD pl (0, 0)).1 0 ^^^ chars.getD (planes.getD pl (0, 0)).2 0) ∧
    (rotR P j (chars.getD a2 0) = chars.getD (planes.getD pl (0, 0)).1 0 ∨
      rotR P j (chars.getD a2 0) = chars.getD (planes.getD pl (0, 0)).2 0 ∨
      rotR P j (chars.getD a2 0) =
        chars.getD (planes.getD pl (0, 0)).1 0 ^^^ chars.getD (planes.getD pl (0, 0)).2 0) ∧
    rotR P j (chars.getD a1 0) ≠ rotR P j (chars.getD a2 0) := by
  unfold okPair at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, or_assoc.1 h2, or_assoc.1 h3, h4⟩

end QEDVerify.Check21
