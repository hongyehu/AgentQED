/-
Verified checker for code11–code13: rotations of the masks of rows (the translation
normalisation of the top-level combinations, C13-R19).

* `rotN_testBit`: what a rotation of a mask is, bit by bit.
* `xorsel_iterR`: if rotating every mask of a group gives the combination `img[i]`, then the
  `j`-th image of a combination under `symR` is the combination rotated `k j` times.
* `exists_normal_comb`: every nonzero combination has an image that `isNormal` accepts.
* `avoid_shift`: if a combination avoids every row met by a word, its rotation by `m` rows
  avoids every row met by the word translated by `m` positions (the columns rotate with the
  shift, `chkRotCol`).
-/
import QEDVerify.Check11Cover
import QEDVerify.Check08Wlog

namespace QEDVerify.Check11

open QEDVerify QEDVerify.Check08 QEDVerify.Check08v2
open QEDVerify.Check08.Bridge (bz bz_xor bz_inj)

/-! ### Rotation of the bits below `n` -/

theorem foldl_cond_or_testBit (p : ℕ → Bool) (g : ℕ → ℕ) (i : ℕ) : ∀ (n a : ℕ),
    ((List.range n).foldl (fun a b => if p b then a ||| (1 <<< g b) else a) a).testBit i = true ↔
      (a.testBit i = true ∨ ∃ b, b < n ∧ p b = true ∧ g b = i) := by
  intro n
  induction n with
  | zero =>
    intro a
    simp
  | succ n ih =>
    intro a
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    constructor
    · intro h
      by_cases hp : p n = true
      · rw [ite_eq_left hp, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · rcases (ih a).1 h with h1 | ⟨b, hb, h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨b, by omega, h1, h2⟩
        · exact Or.inr ⟨n, by omega, hp, (Bridge.testBit_one_shiftLeft _ _).1 h⟩
      · rw [ite_eq_right hp] at h
        rcases (ih a).1 h with h1 | ⟨b, hb, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨b, by omega, h1, h2⟩
    · intro h
      have hprev : (a.testBit i = true ∨ ∃ b, b < n ∧ p b = true ∧ g b = i) ∨
          (p n = true ∧ g n = i) := by
        rcases h with h | ⟨b, hb, h1, h2⟩
        · exact Or.inl (Or.inl h)
        · by_cases hbn : b = n
          · rw [hbn] at h1 h2
            exact Or.inr ⟨h1, h2⟩
          · exact Or.inl (Or.inr ⟨b, by omega, h1, h2⟩)
      rcases hprev with h1 | ⟨h1, h2⟩
      · by_cases hp : p n = true
        · rw [ite_eq_left hp, Nat.testBit_or, Bool.or_eq_true]
          exact Or.inl ((ih a).2 h1)
        · rw [ite_eq_right hp]
          exact (ih a).2 h1
      · rw [ite_eq_left h1, Nat.testBit_or, Bool.or_eq_true]
        exact Or.inr ((Bridge.testBit_one_shiftLeft _ _).2 h2)

theorem rotN_testBit (n k x b' : ℕ) :
    (rotN n k x).testBit b' = true ↔ ∃ b, b < n ∧ x.testBit b = true ∧ (b + k) % n = b' := by
  unfold rotN
  rw [foldl_cond_or_testBit, Nat.zero_testBit]
  constructor
  · rintro (h | h)
    · exact absurd h Bool.false_ne_true
    · exact h
  · exact Or.inr

theorem mod_add_inj {n b0 b1 k : ℕ} (h0 : b0 < n) (h1 : b1 < n) (h : (b0 + k) % n = (b1 + k) % n) :
    b0 = b1 := by
  have e0 := Nat.div_add_mod (b0 + k) n
  have e1 := Nat.div_add_mod (b1 + k) n
  rw [h] at e0
  have hn : 0 < n := by omega
  -- `b0 - b1` is a multiple of `n` smaller than `n`
  rcases Nat.lt_or_ge ((b0 + k) / n) ((b1 + k) / n) with hlt | hge
  · have : n * ((b0 + k) / n) + n ≤ n * ((b1 + k) / n) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left n hlt
    omega
  · rcases Nat.lt_or_ge ((b1 + k) / n) ((b0 + k) / n) with hlt' | hge'
    · have : n * ((b1 + k) / n) + n ≤ n * ((b0 + k) / n) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left n hlt'
      omega
    · have : (b0 + k) / n = (b1 + k) / n := le_antisymm hge' hge
      rw [this] at e0
      omega

/-- The bit `(b + k) % n` of the rotation is the bit `b` of the mask (`b < n`). -/
theorem rotN_testBit_of_lt {n k x b : ℕ} (hb : b < n) :
    (rotN n k x).testBit ((b + k) % n) = x.testBit b := by
  apply Bool.eq_iff_iff.2
  rw [rotN_testBit]
  constructor
  · rintro ⟨b0, hb0, h1, h2⟩
    rw [mod_add_inj hb0 hb h2] at h1
    exact h1
  · intro h
    exact ⟨b, hb, h, rfl⟩

theorem rotN_testBit_ge {n k x b' : ℕ} (hb : n ≤ b') : (rotN n k x).testBit b' = false := by
  cases h : (rotN n k x).testBit b' with
  | false => rfl
  | true =>
    obtain ⟨b, hb0, -, h2⟩ := (rotN_testBit n k x b').1 h
    have hn : 0 < n := by omega
    have := Nat.mod_lt (b + k) hn
    omega

/-- Every bit below `n` is the image of a bit below `n`. -/
theorem rot_pre {n k b' : ℕ} (hb : b' < n) : ∃ b, b < n ∧ (b + k) % n = b' := by
  refine ⟨(b' + (n - k % n)) % n, Nat.mod_lt _ (by omega), ?_⟩
  have hk := Nat.mod_lt k (show 0 < n by omega)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have e : n - k % n + k = n * (k / n + 1) := by
    have := Nat.div_add_mod k n
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem rotN_xor (n k x y : ℕ) : rotN n k (x ^^^ y) = rotN n k x ^^^ rotN n k y := by
  apply Nat.eq_of_testBit_eq
  intro b'
  rw [Nat.testBit_xor]
  by_cases hb : b' < n
  · obtain ⟨b, hb0, rfl⟩ := rot_pre (k := k) hb
    rw [rotN_testBit_of_lt hb0, rotN_testBit_of_lt hb0, rotN_testBit_of_lt hb0, Nat.testBit_xor]
  · rw [rotN_testBit_ge (Nat.le_of_not_lt hb), rotN_testBit_ge (Nat.le_of_not_lt hb),
      rotN_testBit_ge (Nat.le_of_not_lt hb)]
    rfl

theorem rotN_zero (n k : ℕ) : rotN n k 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b'
  rw [Nat.zero_testBit]
  cases h : (rotN n k 0).testBit b' with
  | false => rfl
  | true =>
    obtain ⟨b, -, h1, -⟩ := (rotN_testBit n k 0 b').1 h
    rw [Nat.zero_testBit] at h1
    exact absurd h1 Bool.false_ne_true

/-! ### Linear maps and combinations -/

/-- A map that commutes with `^^^` and fixes `0`. -/
def IsLin (L : ℕ → ℕ) : Prop := L 0 = 0 ∧ ∀ a b, L (a ^^^ b) = L a ^^^ L b

theorem isLin_rotN (n k : ℕ) : IsLin (rotN n k) := ⟨rotN_zero n k, rotN_xor n k⟩

theorem isLin_iterate {L : ℕ → ℕ} (hL : IsLin L) : ∀ m, IsLin (Nat.iterate L m) := by
  intro m
  induction m with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ m ih =>
    refine ⟨?_, fun a b => ?_⟩
    · rw [Function.iterate_succ_apply', ih.1, hL.1]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih.2, hL.2]

theorem isLin_xorsel (g : List ℕ) : IsLin (xorsel g) := by
  refine ⟨?_, fun a b => xorsel_xor g a b⟩
  apply Nat.eq_of_testBit_eq
  intro x
  apply bz_inj
  rw [xorsel_bit, Nat.zero_testBit, bz_false]
  apply Finset.sum_eq_zero
  intro j _
  rw [Nat.zero_testBit, bz_false, zero_mul]

theorem xorselAux_lin {L : ℕ → ℕ} (hL : IsLin L) (c : ℕ) : ∀ (bs : List ℕ) (i acc : ℕ),
    L (xorselAux bs c i acc) = xorselAux (bs.map L) c i (L acc) := by
  intro bs
  induction bs with
  | nil => intro i acc; rfl
  | cons b bs ih =>
    intro i acc
    simp only [xorselAux, List.map_cons]
    rw [ih]
    congr 1
    split
    · exact hL.2 acc b
    · rfl

theorem xorsel_lin {L : ℕ → ℕ} (hL : IsLin L) (bs : List ℕ) (c : ℕ) :
    L (xorsel bs c) = xorsel (bs.map L) c := by
  unfold xorsel
  rw [xorselAux_lin hL, hL.1]

theorem isLin_symR (sy : Sym) : IsLin (symR sy) := isLin_xorsel sy.img

theorem iterR_eq (sy : Sym) : ∀ j cc, iterR sy j cc = Nat.iterate (symR sy) j cc := by
  intro j
  induction j with
  | zero => intro cc; rfl
  | succ j ih =>
    intro cc
    rw [iterR, ih, Function.iterate_succ_apply]

/-! ### What `symOK` gives -/

/-- The facts of a valid symmetry of a group `g` of masks of `nr` rows. -/
structure SymFacts (g : List ℕ) (nr : ℕ) (sy : Sym) : Prop where
  len : sy.img.length = g.length
  ord : 0 < sy.ord
  imglt : ∀ i, i < g.length → sy.img.getD i 0 < 2 ^ g.length
  rot : ∀ i, i < g.length → rotIter nr sy.k (g.getD i 0) = xorsel g (sy.img.getD i 0)
  period : ∀ i, i < g.length → iterR sy sy.ord (1 <<< i) = 1 <<< i

theorem map_eq_of_getD {f h : ℕ → ℕ} {l l' : List ℕ} (hlen : l.length = l'.length)
    (heq : ∀ i, i < l.length → f (l.getD i 0) = h (l'.getD i 0)) : l.map f = l'.map h := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_map]
    have hi : i < l.length := by simpa using h1
    have hi' : i < l'.length := by rw [← hlen]; exact hi
    have := heq i hi
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
    exact this

theorem rotIter_eq (n : ℕ) : ∀ k x, rotIter n k x = Nat.iterate (rotN n 1) k x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [rotIter, ih, Function.iterate_succ_apply']

/-- Rotating a combination is applying `symR` to the combination. -/
theorem rotIter_xorsel {g : List ℕ} {nr : ℕ} {sy : Sym} (hs : SymFacts g nr sy) (cc : ℕ) :
    rotIter nr sy.k (xorsel g cc) = xorsel g (symR sy cc) := by
  rw [rotIter_eq, xorsel_lin (isLin_iterate (isLin_rotN nr 1) sy.k)]
  have h1 : g.map (Nat.iterate (rotN nr 1) sy.k) = sy.img.map (xorsel g) :=
    map_eq_of_getD hs.len.symm (fun i hi => by rw [← rotIter_eq]; exact hs.rot i hi)
  rw [h1, ← xorsel_lin (isLin_xorsel g)]
  rfl

/-- The `j`-th image of a combination is the combination rotated `k j` rows. -/
theorem xorsel_iterR {g : List ℕ} {nr : ℕ} {sy : Sym} (hs : SymFacts g nr sy) :
    ∀ j cc, xorsel g (iterR sy j cc) = Nat.iterate (rotN nr 1) (sy.k * j) (xorsel g cc) := by
  intro j
  induction j with
  | zero => intro cc; rfl
  | succ j ih =>
    intro cc
    rw [iterR, ih, ← rotIter_xorsel hs cc, rotIter_eq, ← Function.iterate_add_apply,
      Nat.mul_succ, Nat.add_comm (sy.k * j) sy.k]

/-! ### The orbit of a combination -/

theorem xorsel_lt (bs : List ℕ) (c n : ℕ) (h : ∀ i, i < bs.length → bs.getD i 0 < 2 ^ n) :
    xorsel bs c < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro x hx
  cases hb : (xorsel bs c).testBit x with
  | false => rfl
  | true =>
    obtain ⟨b, hb', hbx⟩ := (orAll_testBit bs x).1 (xorsel_sub bs c x hb)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb'
    have h1 := h i hi
    rw [List.getD_eq_getElem _ _ hi] at h1
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hx))] at hbx
    exact absurd hbx Bool.false_ne_true

theorem iterR_lt {g : List ℕ} {nr : ℕ} {sy : Sym} (hs : SymFacts g nr sy) :
    ∀ j cc, iterR sy j cc < 2 ^ g.length ∨ j = 0 := by
  intro j
  induction j with
  | zero => intro cc; exact Or.inr rfl
  | succ j ih =>
    intro cc
    left
    rw [iterR]
    rcases ih (symR sy cc) with h | h
    · exact h
    · rw [h]
      exact xorsel_lt sy.img cc g.length (fun i hi => hs.imglt i (by rw [← hs.len]; exact hi))

theorem iterR_add (sy : Sym) : ∀ a b cc, iterR sy (a + b) cc = iterR sy a (iterR sy b cc) := by
  intro a b cc
  rw [iterR_eq, iterR_eq, iterR_eq, Function.iterate_add_apply]

theorem iterR_zero_comb (sy : Sym) (j : ℕ) : iterR sy j 0 = 0 := by
  rw [iterR_eq]
  exact (isLin_iterate (isLin_symR sy) j).1

/-- A combination below `2 ^ len` is the combination of the unit vectors it selects. -/
theorem xorsel_units (len c : ℕ) (hc : c < 2 ^ len) :
    xorsel ((List.range len).map fun i => 1 <<< i) c = c := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply bz_inj
  rw [xorsel_bit, List.length_map, List.length_range]
  by_cases hx : x < len
  · rw [Finset.sum_eq_single x]
    · have e : ((List.range len).map fun i => 1 <<< i).getD x 0 = 1 <<< x := by
        rw [List.getD_eq_getElem _ _ (by simpa using hx)]
        simp
      rw [e, (Bridge.testBit_one_shiftLeft x x).2 rfl, bz_true, mul_one]
    · intro j hj hne
      have e : ((List.range len).map fun i => 1 <<< i).getD j 0 = 1 <<< j := by
        rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 hj)]
        simp
      have h1 : (1 <<< j).testBit x = false := by
        cases h2 : (1 <<< j).testBit x with
        | false => rfl
        | true => exact absurd ((Bridge.testBit_one_shiftLeft j x).1 h2) hne
      rw [e, h1, bz_false, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hx) h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_of_not_lt hx)))]
    apply Finset.sum_eq_zero
    intro j hj
    have e : ((List.range len).map fun i => 1 <<< i).getD j 0 = 1 <<< j := by
      rw [List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 hj)]
      simp
    have h1 : (1 <<< j).testBit x = false := by
      cases h2 : (1 <<< j).testBit x with
      | false => rfl
      | true =>
        have := (Bridge.testBit_one_shiftLeft j x).1 h2
        have := Finset.mem_range.1 hj
        omega
    rw [e, h1, bz_false, mul_zero]

/-- `ord` images give back the combination. -/
theorem iterR_period {g : List ℕ} {nr : ℕ} {sy : Sym} (hs : SymFacts g nr sy) (c : ℕ)
    (hc : c < 2 ^ g.length) : iterR sy sy.ord c = c := by
  have hL := isLin_iterate (isLin_symR sy) sy.ord
  rw [iterR_eq, ← xorsel_units g.length c hc, xorsel_lin hL]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply, ← iterR_eq]
  exact hs.period i (List.mem_range.1 hi)

theorem normalAux_iff (sy : Sym) (cc : ℕ) : ∀ f d,
    normalAux sy cc f d = true ↔ ∀ j, j < f → cc ≤ iterR sy j d := by
  intro f
  induction f with
  | zero =>
    intro d
    simp [normalAux]
  | succ f ih =>
    intro d
    simp only [normalAux, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      cases j with
      | zero => exact h1
      | succ j => exact h2 j (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩

/-- **Every nonzero combination has a normal image.** -/
theorem exists_normal_comb {g : List ℕ} {nr : ℕ} {sy : Sym} (hs : SymFacts g nr sy) {cc0 : ℕ}
    (h1 : 1 ≤ cc0) (h2 : cc0 < 2 ^ g.length) :
    ∃ j0, j0 < sy.ord ∧ isNormal sy (iterR sy j0 cc0) = true ∧ 1 ≤ iterR sy j0 cc0 ∧
      iterR sy j0 cc0 < 2 ^ g.length := by
  obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (Finset.range sy.ord)
    (fun j => iterR sy j cc0) ⟨0, Finset.mem_range.2 hs.ord⟩
  have hj0' := Finset.mem_range.1 hj0
  have hlt : iterR sy j0 cc0 < 2 ^ g.length := by
    rcases iterR_lt hs j0 cc0 with h | h
    · exact h
    · rw [h]; exact h2
  refine ⟨j0, hj0', ?_, ?_, hlt⟩
  · unfold isNormal
    rw [normalAux_iff]
    intro j hj
    -- `R^j (R^j0 cc0) = R^((j + j0) mod ord) cc0`
    have hper : ∀ m, iterR sy m cc0 = iterR sy (m % sy.ord) cc0 := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m sy.ord]
      rw [Nat.add_comm, iterR_add]
      congr 1
      generalize m / sy.ord = q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, iterR_add, iterR_period hs cc0 h2, ih]
    have h3 := hper (j + j0)
    rw [← iterR_add, h3]
    exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ hs.ord))
  · by_contra h0
    have hz : iterR sy j0 cc0 = 0 := by omega
    have h3 : iterR sy (sy.ord - j0 + j0) cc0 = cc0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hj0'), iterR_period hs cc0 h2]
    rw [iterR_add, hz, iterR_zero_comb] at h3
    omega

/-! ### Rotating the columns with the shift -/

theorem chkRotCol_spec {t : SliceTab} {M e : ℕ} (h : chkRotCol t M e = true) {l : ℕ}
    (hl : l < t.nQ) : shG M l < t.nQ ∧ t.c (shG M l) e = rotN (t.rowsAt e).size 1 (t.c l e) := by
  unfold chkRotCol at h
  obtain ⟨h1, h2⟩ := Bridge.and_true' (Bridge.allR_iff.1 h l hl)
  exact ⟨of_decide_eq_true h1, beq_iff_eq.1 h2⟩

/-- **Avoidance moves with the shift.**  If a row `b` met by the word translated by `m`
positions lies in the combination rotated by `m` rows, then some row met by the word lies in
the combination. -/
theorem avoid_shift {t : SliceTab} {M e : ℕ} (hM : 0 < M) (h : chkRotCol t M e = true)
    (s : ℕ) : ∀ m l, l < t.nQ → ∀ b,
      (Nat.iterate (rotN (t.rowsAt e).size 1) m s).testBit b = true →
      (t.c (Wlog.shK M m l) e).testBit b = true →
      ∃ b0, s.testBit b0 = true ∧ (t.c l e).testBit b0 = true := by
  intro m
  induction m with
  | zero =>
    intro l _ b h1 h2
    rw [Wlog.shK_of_mod (Nat.zero_mod M)] at h2
    exact ⟨b, h1, h2⟩
  | succ m ih =>
    intro l hl b h1 h2
    -- the shifted position stays in the slice
    have hlt : ∀ j, Wlog.shK M j l < t.nQ := by
      intro j
      induction j with
      | zero => rw [Wlog.shK_of_mod (Nat.zero_mod M)]; exact hl
      | succ j ihj =>
        rw [← Wlog.shK_shK hM 1 j l]
        exact (chkRotCol_spec h ihj).1
    rw [Function.iterate_succ_apply'] at h1
    rw [← Wlog.shK_shK hM 1 m l, ← Wlog.shG_eq, (chkRotCol_spec h (hlt m)).2] at h2
    obtain ⟨b1, hb1, h3, h4⟩ := (rotN_testBit _ 1 _ b).1 h1
    obtain ⟨b2, hb2, h5, h6⟩ := (rotN_testBit _ 1 _ b).1 h2
    rw [← h6] at h4
    rw [mod_add_inj hb1 hb2 h4] at h3
    exact ih l hl b2 h3 h5

end QEDVerify.Check11
