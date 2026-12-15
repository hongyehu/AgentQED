/-
Verified checker for the "patch cover" search: words as arrays of 60-bit chunks, the coset
search and the test of one rectangle.

* `cntR p k` — the number of `i < k` with `p i`; `pop60_eq`, `cwtAndNot_eq` — the table-driven
  popcount counts bits.
* `cval nw a` — the mask represented by a chunk array; `cval_cxor`, `cval_toChunks`.
* `cosetF_sound`, `cosetQ_sound` — a nonzero result of the coset search means that no element of
  the coset has at most `W` bits (frozen-coordinate bound, C29-R9).
* `metric_sp` — the change of basis keeps the span (row additions, C29-R10).
* `inspect_sound` — the test of one rectangle: every sum of label pivots plus outputs either has
  label zero or more than `W` bits below `n`.
-/
import QEDVerify.Check29Span

namespace QEDVerify.Check29

open QEDVerify

/-! ### Counting -/

/-- The number of `i < k` with `p i`. -/
def cntR (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntR p k + (if p k = true then 1 else 0)

theorem cntR_congr {p q : ℕ → Bool} : ∀ k, (∀ i, i < k → p i = q i) → cntR p k = cntR q k := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro h
    show cntR p k + (if p k = true then 1 else 0) = cntR q k + (if q k = true then 1 else 0)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem cntR_mono {p q : ℕ → Bool} :
    ∀ k, (∀ i, i < k → p i = true → q i = true) → cntR p k ≤ cntR q k := by
  intro k
  induction k with
  | zero => exact fun _ => Nat.le_refl _
  | succ k ih =>
    intro h
    show cntR p k + (if p k = true then 1 else 0) ≤ cntR q k + (if q k = true then 1 else 0)
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    by_cases hp : p k = true
    · rw [ite_eq_left hp, ite_eq_left (h k (Nat.lt_succ_self k) hp)]
      exact Nat.add_le_add_right h1 1
    · rw [ite_eq_right hp]
      exact Nat.le_trans h1 (Nat.le_add_right _ _)

theorem cntR_add (p : ℕ → Bool) (k : ℕ) :
    ∀ l, cntR p (k + l) = cntR p k + cntR (fun j => p (k + j)) l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
    show cntR p (k + l) + (if p (k + l) = true then 1 else 0) =
      cntR p k + (cntR (fun j => p (k + j)) l + (if p (k + l) = true then 1 else 0))
    rw [ih, Nat.add_assoc]

theorem cntR_zero {p : ℕ → Bool} : ∀ k, (∀ i, i < k → p i = false) → cntR p k = 0 := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro h
    show cntR p k + (if p k = true then 1 else 0) = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    rfl

theorem cntR_le (p : ℕ → Bool) : ∀ k, cntR p k ≤ k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    show cntR p k + (if p k = true then 1 else 0) ≤ k + 1
    by_cases hp : p k = true
    · rw [ite_eq_left hp]
      exact Nat.add_le_add_right ih 1
    · rw [ite_eq_right hp]
      exact Nat.le_trans ih (Nat.le_succ k)

theorem cntR_shift (p : ℕ → Bool) :
    ∀ k, cntR p (k + 1) = (if p 0 = true then 1 else 0) + cntR (fun j => p (j + 1)) k := by
  intro k
  induction k with
  | zero =>
    show 0 + (if p 0 = true then 1 else 0) = (if p 0 = true then 1 else 0) + 0
    rw [Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    show cntR p (k + 1) + (if p (k + 1) = true then 1 else 0) =
      (if p 0 = true then 1 else 0) +
        (cntR (fun j => p (j + 1)) k + (if p (k + 1) = true then 1 else 0))
    rw [ih, Nat.add_assoc]

/-! ### The popcount table -/

theorem popSlow_eq : ∀ (fuel x : ℕ), popSlow fuel x = cntR (fun j => x.testBit j) fuel := by
  intro fuel
  induction fuel with
  | zero => exact fun _ => rfl
  | succ fuel ih =>
    intro x
    show x % 2 + popSlow fuel (x / 2) = cntR (fun j => x.testBit j) (fuel + 1)
    rw [cntR_shift, ih (x / 2)]
    have h1 : cntR (fun j => x.testBit (j + 1)) fuel = cntR (fun j => (x / 2).testBit j) fuel :=
      cntR_congr fuel (fun i _ => Nat.testBit_add_one x i)
    rw [h1, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h]
      rfl
    · rw [h]
      rfl

theorem tbl_get (T : Array UInt8) (x : ℕ) (hx : x < T.size) : (ByteArray.mk T).get! x = T[x] := by
  show T[x]! = T[x]
  exact getElem!_pos T x hx

theorem pop16_eq {x : ℕ} (hx : x < 65536) : pop16 x = cntR (fun j => x.testBit j) 16 := by
  have h1 : pop16 x = ((ByteArray.mk
      (Array.ofFn (n := 65536) fun i => (popSlow 16 i.val).toUInt8)).get! x).toNat := rfl
  have hsz : x < (Array.ofFn (n := 65536) fun i => (popSlow 16 i.val).toUInt8).size := by
    rw [Array.size_ofFn]
    exact hx
  rw [h1, tbl_get _ x hsz, Array.getElem_ofFn]
  show (UInt8.ofNat (popSlow 16 x)).toNat = _
  rw [UInt8.toNat_ofNat', popSlow_eq]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (cntR_le _ 16) (by decide)

theorem and_65535_lt (y : ℕ) : y &&& 65535 < 65536 := by
  have h : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by norm_num)

theorem testBit_and_65535 (y j : ℕ) : (y &&& 65535).testBit j = (y.testBit j && decide (j < 16)) := by
  have h : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
  rw [Nat.testBit_and, h, Nat.testBit_two_pow_sub_one]

theorem and_4095_lt (y : ℕ) : y &&& 4095 < 65536 := by
  have h : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [h, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem testBit_and_4095 (y j : ℕ) : (y &&& 4095).testBit j = (y.testBit j && decide (j < 12)) := by
  have h : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [Nat.testBit_and, h, Nat.testBit_two_pow_sub_one]

/-- Sixteen bits of `c` from position `s`. -/
theorem piece16 (c s : ℕ) :
    pop16 ((c >>> s) &&& 65535) = cntR (fun j => c.testBit (s + j)) 16 := by
  rw [pop16_eq (and_65535_lt _)]
  apply cntR_congr
  intro j hj
  rw [testBit_and_65535, Nat.testBit_shiftRight, decide_eq_true hj, Bool.and_true]

/-- Twelve bits of `c` from position `s`. -/
theorem piece12 (c s : ℕ) :
    pop16 ((c >>> s) &&& 4095) = cntR (fun j => c.testBit (s + j)) 12 := by
  rw [pop16_eq (and_4095_lt _)]
  have h1 := cntR_add (fun j => ((c >>> s) &&& 4095).testBit j) 12 4
  have h2 : cntR (fun j => ((c >>> s) &&& 4095).testBit (12 + j)) 4 = 0 := by
    apply cntR_zero
    intro j _
    rw [testBit_and_4095, decide_eq_false (by omega), Bool.and_false]
  rw [h2, Nat.add_zero] at h1
  rw [show (16 : ℕ) = 12 + 4 from rfl, h1]
  apply cntR_congr
  intro j hj
  rw [testBit_and_4095, Nat.testBit_shiftRight, decide_eq_true hj, Bool.and_true]

theorem pop60_eq (c : ℕ) : pop60 c = cntR (fun j => c.testBit j) 60 := by
  have h0 : pop16 (c &&& 65535) = cntR (fun j => c.testBit j) 16 := by
    have h := piece16 c 0
    rw [Nat.shiftRight_zero] at h
    rw [h]
    apply cntR_congr
    intro j _
    rw [Nat.zero_add]
  have e1 := cntR_add (fun j => c.testBit j) 16 44
  have e2 := cntR_add (fun j => c.testBit (16 + j)) 16 28
  have e3 := cntR_add (fun j => c.testBit (16 + (16 + j))) 16 12
  have c2 : cntR (fun j => c.testBit (16 + (16 + j))) 16 = cntR (fun j => c.testBit (32 + j)) 16 :=
    cntR_congr 16 (fun j _ => by rw [← Nat.add_assoc])
  have c3 : cntR (fun j => c.testBit (16 + (16 + (16 + j)))) 12 =
      cntR (fun j => c.testBit (48 + j)) 12 :=
    cntR_congr 12 (fun j _ => by rw [← Nat.add_assoc, ← Nat.add_assoc])
  show pop16 (c &&& 65535) + pop16 ((c >>> 16) &&& 65535) + pop16 ((c >>> 32) &&& 65535) +
    pop16 ((c >>> 48) &&& 4095) = cntR (fun j => c.testBit j) 60
  rw [h0, piece16 c 16, piece16 c 32, piece12 c 48, show (60 : ℕ) = 16 + 44 from rfl, e1,
    show (44 : ℕ) = 16 + 28 from rfl, e2, show (28 : ℕ) = 16 + 12 from rfl, e3, c2, c3]
  omega

/-! ### Chunk arrays -/

theorem getD_ofFn {nw : ℕ} (f : Fin nw → ℕ) (k : ℕ) :
    (Array.ofFn f).getD k 0 = if h : k < nw then f ⟨k, h⟩ else 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : k < nw
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

theorem cbit_empty (i : ℕ) : cbit #[] i = false := by
  unfold cbit
  have h : (#[] : Array ℕ).getD (i / 60) 0 = 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.zero_le _)]
    rfl
  rw [h, Nat.zero_testBit]

theorem cbit_cxor {nw : ℕ} (a b : Chunks) {i : ℕ} (hi : i < 60 * nw) :
    cbit (cxor nw a b) i = (cbit a i ^^ cbit b i) := by
  unfold cbit cxor
  have hk : i / 60 < nw := by omega
  rw [getD_ofFn, dite_eq_left hk, Nat.testBit_xor]

theorem cbit_cor {nw : ℕ} (a b : Chunks) {i : ℕ} (hi : i < 60 * nw) :
    cbit (cor nw a b) i = (cbit a i || cbit b i) := by
  unfold cbit cor
  have hk : i / 60 < nw := by omega
  rw [getD_ofFn, dite_eq_left hk, Nat.testBit_or]

theorem cbit_toChunks {nw : ℕ} (x : ℕ) {i : ℕ} (hi : i < 60 * nw) :
    cbit (toChunks nw x) i = x.testBit i := by
  unfold cbit toChunks
  have hk : i / 60 < nw := by omega
  have hm : (1152921504606846975 : ℕ) = 2 ^ 60 - 1 := by norm_num
  have hlt : i % 60 < 60 := Nat.mod_lt _ (by decide)
  have hi' : 60 * (i / 60) + i % 60 = i := Nat.div_add_mod i 60
  rw [getD_ofFn, dite_eq_left hk, Nat.testBit_and, hm, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight, decide_eq_true hlt, Bool.and_true, hi']

/-- The mask represented by the first `nw` chunks. -/
def cval : ℕ → Chunks → ℕ
  | 0, _ => 0
  | k + 1, a => cval k a ||| ((a.getD k 0 % 2 ^ 60) <<< (60 * k))

theorem testBit_cval (a : Chunks) :
    ∀ (nw i : ℕ), (cval nw a).testBit i = (decide (i < 60 * nw) && cbit a i) := by
  intro nw
  induction nw with
  | zero =>
    intro i
    show (0 : ℕ).testBit i = _
    rw [Nat.zero_testBit, decide_eq_false (by omega), Bool.false_and]
  | succ k ih =>
    intro i
    show (cval k a ||| ((a.getD k 0 % 2 ^ 60) <<< (60 * k))).testBit i = _
    rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    by_cases h1 : i < 60 * k
    · rw [decide_eq_true h1, decide_eq_false (show ¬i ≥ 60 * k by omega),
        decide_eq_true (show i < 60 * (k + 1) by omega), Bool.false_and, Bool.or_false]
    · by_cases h2 : i < 60 * (k + 1)
      · have hd : i / 60 = k := by omega
        have hmod : i % 60 = i - 60 * k := by omega
        rw [decide_eq_false h1, decide_eq_true (show i ≥ 60 * k by omega), decide_eq_true h2,
          decide_eq_true (show i - 60 * k < 60 by omega), Bool.false_and, Bool.false_or,
          Bool.true_and, Bool.true_and, Bool.true_and]
        unfold cbit
        rw [hd, hmod]
      · rw [decide_eq_false h1, decide_eq_false h2,
          decide_eq_false (show ¬i - 60 * k < 60 by omega)]
        simp

theorem cval_cxor (nw : ℕ) (a b : Chunks) : cval nw (cxor nw a b) = cval nw a ^^^ cval nw b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_cval, testBit_cval, testBit_cval]
  by_cases hi : i < 60 * nw
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Bool.true_and, cbit_cxor a b hi]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and, Bool.false_and]
    rfl

theorem cval_toChunks {nw x : ℕ} (hx : x < 2 ^ (60 * nw)) : cval nw (toChunks nw x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_cval]
  by_cases hi : i < 60 * nw
  · rw [decide_eq_true hi, Bool.true_and, cbit_toChunks x hi]
  · rw [decide_eq_false hi, Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))

theorem cwtAndNot_succ (a u : Chunks) (k : ℕ) : cwtAndNot a u (k + 1) =
    cwtAndNot a u k + pop60 (a.getD k 0 ^^^ (a.getD k 0 &&& u.getD k 0)) := rfl

theorem cwtAndNot_eq (a u : Chunks) :
    ∀ (k : ℕ), cwtAndNot a u k = cntR (fun i => cbit a i && !cbit u i) (60 * k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cwtAndNot_succ, ih, pop60_eq, show 60 * (k + 1) = 60 * k + 60 from by omega, cntR_add]
    congr 1
    apply cntR_congr
    intro j hj
    have hd : (60 * k + j) / 60 = k := by omega
    have hm : (60 * k + j) % 60 = j := by omega
    show _ = (cbit a (60 * k + j) && !cbit u (60 * k + j))
    unfold cbit
    rw [hd, hm, Nat.testBit_xor, Nat.testBit_and]
    cases (a.getD k 0).testBit j <;> cases (u.getD k 0).testBit j <;> rfl

theorem cval_empty (nw : ℕ) : cval nw #[] = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_cval, cbit_empty, Bool.and_false, Nat.zero_testBit]

/-! ### The coset search -/

/-- The masks of a list of words. -/
def MaskOf (nw : ℕ) (rows : List Chunks) : ℕ → Prop := fun y => ∃ r ∈ rows, cval nw r = y

theorem GL_cons {nw : ℕ} {s : Chunks} {rest : List Chunks} {z : ℕ}
    (hz : Sp (MaskOf nw (s :: rest)) z) : Sp (MaskOf nw rest) z ∨ Sp (MaskOf nw rest) (z ^^^ cval nw s) := by
  apply Sp.insert_cases
  apply Sp.mono _ hz
  rintro y ⟨r, hr, rfl⟩
  rcases List.mem_cons.1 hr with hr | hr
  · right
    rw [hr]
  · left
    exact ⟨r, hr, rfl⟩

theorem GL_nil {nw : ℕ} {z : ℕ} (hz : Sp (MaskOf nw []) z) : z = 0 :=
  Sp.eq_zero_of_empty (fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil) hz

theorem topU_cons (nw : ℕ) (s : Chunks) (rest : List Chunks) :
    topU (mkChain nw (s :: rest)) = cor nw s (topU (mkChain nw rest)) := rfl

/-- Every element of the span lies inside the union recorded at the top of the chain. -/
theorem chain_bits (nw : ℕ) : ∀ (rows : List Chunks) (z : ℕ), Sp (MaskOf nw rows) z →
    ∀ i, i < 60 * nw → z.testBit i = true → cbit (topU (mkChain nw rows)) i = true := by
  intro rows
  induction rows with
  | nil =>
    intro z hz i _ hbit
    rw [GL_nil hz, Nat.zero_testBit] at hbit
    exact absurd hbit Bool.false_ne_true
  | cons s rest ih =>
    intro z hz i hi hbit
    rw [topU_cons, cbit_cor _ _ hi, Bool.or_eq_true]
    rcases GL_cons hz with h | h
    · exact Or.inr (ih z h i hi hbit)
    · by_cases hs : cbit s i = true
      · exact Or.inl hs
      · right
        apply ih _ h i hi
        rw [Nat.testBit_xor, hbit, testBit_cval, decide_eq_true hi, Bool.true_and,
          Bool.eq_false_iff.2 hs]
        rfl

/-- The frozen-coordinate bound: the bits of `x` outside the union are in every element of the
coset. -/
theorem frozen_le (nw : ℕ) (rows : List Chunks) (x : Chunks) {z : ℕ} (hz : Sp (MaskOf nw rows) z) :
    cwtAndNot x (topU (mkChain nw rows)) nw ≤
      cntR (fun i => (cval nw x ^^^ z).testBit i) (60 * nw) := by
  rw [cwtAndNot_eq]
  apply cntR_mono
  intro i hi hp
  obtain ⟨h1, h2⟩ := and_true' hp
  have hz0 : z.testBit i = false := by
    by_contra hcon
    have h3 := chain_bits nw rows z hz i hi (Bool.eq_true_of_not_eq_false hcon)
    rw [h3] at h2
    exact Bool.false_ne_true h2
  show (cval nw x ^^^ z).testBit i = true
  rw [Nat.testBit_xor, testBit_cval, decide_eq_true hi, Bool.true_and, h1, hz0]
  rfl

theorem xor_coset (a s z : ℕ) : (a ^^^ s) ^^^ (z ^^^ s) = a ^^^ z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit i <;> cases s.testBit i <;> cases z.testBit i <;> rfl

theorem cosetF_nil (W nw : ℕ) (x : Chunks) (acc : ℕ) :
    cosetF W nw [] x acc = if W < cwtAndNot x #[] nw then acc + 1 else 0 := rfl

theorem cosetF_cons_prune {W nw : ℕ} {s u : Chunks} {rest : Chain} {x : Chunks} {acc : ℕ}
    (h : W < cwtAndNot x u nw) : cosetF W nw ((s, u) :: rest) x acc = acc + 1 := by
  rw [cosetF, ite_eq_left h]

theorem cosetF_cons_zero {W nw : ℕ} {s u : Chunks} {rest : Chain} {x : Chunks} {acc : ℕ}
    (h : ¬W < cwtAndNot x u nw) (h2 : cosetF W nw rest x (acc + 1) = 0) :
    cosetF W nw ((s, u) :: rest) x acc = 0 := by
  rw [cosetF, ite_eq_right h, h2]

theorem cosetF_cons_succ {W nw : ℕ} {s u : Chunks} {rest : Chain} {x : Chunks} {acc r : ℕ}
    (h : ¬W < cwtAndNot x u nw) (h2 : cosetF W nw rest x (acc + 1) = r + 1) :
    cosetF W nw ((s, u) :: rest) x acc = cosetF W nw rest (cxor nw x s) (r + 1) := by
  rw [cosetF, ite_eq_right h, h2]

/-- A nonzero result of the unbounded search: no element of the coset has at most `W` bits. -/
theorem cosetF_sound (W nw : ℕ) : ∀ (rows : List Chunks) (x : Chunks) (acc : ℕ),
    cosetF W nw (mkChain nw rows) x acc ≠ 0 → ∀ z, Sp (MaskOf nw rows) z →
      W < cntR (fun i => (cval nw x ^^^ z).testBit i) (60 * nw) := by
  intro rows
  induction rows with
  | nil =>
    intro x acc h z hz
    have h1 : cosetF W nw (mkChain nw []) x acc =
        if W < cwtAndNot x #[] nw then acc + 1 else 0 := rfl
    rw [h1] at h
    by_cases hW : W < cwtAndNot x #[] nw
    · exact Nat.lt_of_lt_of_le hW (frozen_le nw [] x hz)
    · rw [ite_eq_right hW] at h
      exact absurd rfl h
  | cons s rest ih =>
    intro x acc h z hz
    have hch : mkChain nw (s :: rest) =
        (s, cor nw s (topU (mkChain nw rest))) :: mkChain nw rest := rfl
    by_cases hW : W < cwtAndNot x (topU (mkChain nw (s :: rest))) nw
    · exact Nat.lt_of_lt_of_le hW (frozen_le nw (s :: rest) x hz)
    · rw [topU_cons] at hW
      rw [hch] at h
      cases hc : cosetF W nw (mkChain nw rest) x (acc + 1) with
      | zero => exact absurd (cosetF_cons_zero hW hc) h
      | succ r =>
        rw [cosetF_cons_succ hW hc] at h
        rcases GL_cons hz with hz' | hz'
        · exact ih x (acc + 1) (by rw [hc]; exact Nat.succ_ne_zero r) z hz'
        · have h2 := ih (cxor nw x s) (r + 1) h _ hz'
          rw [cval_cxor, xor_coset] at h2
          exact h2

theorem cosetQ_zero (W nw : ℕ) (ch : Chain) (x : Chunks) : cosetQ W nw ch x 0 = 0 := by
  cases ch with
  | nil => rfl
  | cons e rest =>
    obtain ⟨s, u⟩ := e
    rfl

theorem cosetQ_nil (W nw : ℕ) (x : Chunks) (b : ℕ) :
    cosetQ W nw [] x (b + 1) = if W < cwtAndNot x #[] nw then b + 1 else 0 := rfl

theorem cosetQ_cons_zero {W nw : ℕ} {s u : Chunks} {rest : Chain} {x : Chunks} {b : ℕ}
    (h : ¬W < cwtAndNot x u nw) (h2 : cosetQ W nw rest x b = 0) :
    cosetQ W nw ((s, u) :: rest) x (b + 1) = 0 := by
  rw [cosetQ]
  show (if W < cwtAndNot x u nw then b + 1
    else match cosetQ W nw rest x b with
      | 0 => 0
      | r + 1 => cosetQ W nw rest (cxor nw x s) r) = 0
  rw [ite_eq_right h, h2]

theorem cosetQ_cons_succ {W nw : ℕ} {s u : Chunks} {rest : Chain} {x : Chunks} {b r : ℕ}
    (h : ¬W < cwtAndNot x u nw) (h2 : cosetQ W nw rest x b = r + 1) :
    cosetQ W nw ((s, u) :: rest) x (b + 1) = cosetQ W nw rest (cxor nw x s) r := by
  rw [cosetQ]
  show (if W < cwtAndNot x u nw then b + 1
    else match cosetQ W nw rest x b with
      | 0 => 0
      | r + 1 => cosetQ W nw rest (cxor nw x s) r) = _
  rw [ite_eq_right h, h2]

/-- A nonzero result of the bounded search: no element of the coset has at most `W` bits. -/
theorem cosetQ_sound (W nw : ℕ) : ∀ (rows : List Chunks) (x : Chunks) (b : ℕ),
    cosetQ W nw (mkChain nw rows) x b ≠ 0 → ∀ z, Sp (MaskOf nw rows) z →
      W < cntR (fun i => (cval nw x ^^^ z).testBit i) (60 * nw) := by
  intro rows
  induction rows with
  | nil =>
    intro x b h z hz
    cases b with
    | zero => exact absurd (cosetQ_zero W nw _ x) h
    | succ b =>
      have h1 : cosetQ W nw (mkChain nw []) x (b + 1) =
          if W < cwtAndNot x #[] nw then b + 1 else 0 := rfl
      rw [h1] at h
      by_cases hW : W < cwtAndNot x #[] nw
      · exact Nat.lt_of_lt_of_le hW (frozen_le nw [] x hz)
      · rw [ite_eq_right hW] at h
        exact absurd rfl h
  | cons s rest ih =>
    intro x b h z hz
    cases b with
    | zero => exact absurd (cosetQ_zero W nw _ x) h
    | succ b =>
      have hch : mkChain nw (s :: rest) =
          (s, cor nw s (topU (mkChain nw rest))) :: mkChain nw rest := rfl
      by_cases hW : W < cwtAndNot x (topU (mkChain nw (s :: rest))) nw
      · exact Nat.lt_of_lt_of_le hW (frozen_le nw (s :: rest) x hz)
      · rw [topU_cons] at hW
        rw [hch] at h
        cases hc : cosetQ W nw (mkChain nw rest) x b with
        | zero => exact absurd (cosetQ_cons_zero hW hc) h
        | succ r =>
          rw [cosetQ_cons_succ hW hc] at h
          rcases GL_cons hz with hz' | hz'
          · exact ih x b (by rw [hc]; exact Nat.succ_ne_zero r) z hz'
          · have h2 := ih (cxor nw x s) r h _ hz'
            rw [cval_cxor, xor_coset] at h2
            exact h2

/-! ### The change of basis -/

theorem splitFirst_mem {π : ℕ} : ∀ (rows : List Chunks) (p : Chunks) (rest : List Chunks),
    splitFirst π rows = some (p, rest) → ∀ r ∈ rows, r = p ∨ r ∈ rest := by
  intro rows
  induction rows with
  | nil =>
    intro p rest h
    exact absurd h (by simp [splitFirst])
  | cons r0 rs ih =>
    intro p rest h r hr
    by_cases hc : cbit r0 π = true
    · have h1 : splitFirst π (r0 :: rs) = some (r0, rs) := by
        rw [splitFirst, ite_eq_left hc]
      rw [h1] at h
      have h2 := Option.some.inj h
      have hp : r0 = p := congrArg Prod.fst h2
      have hrest : rs = rest := congrArg Prod.snd h2
      rcases List.mem_cons.1 hr with hr | hr
      · exact Or.inl (hr.trans hp)
      · exact Or.inr (hrest ▸ hr)
    · cases hs : splitFirst π rs with
      | none =>
        have h1 : splitFirst π (r0 :: rs) = none := by
          rw [splitFirst, ite_eq_right hc, hs]
        rw [h1] at h
        exact absurd h (by simp)
      | some pr =>
        obtain ⟨p', rs'⟩ := pr
        have h1 : splitFirst π (r0 :: rs) = some (p', r0 :: rs') := by
          rw [splitFirst, ite_eq_right hc, hs]
        rw [h1] at h
        have h2 := Option.some.inj h
        have hp : p' = p := congrArg Prod.fst h2
        have hrest : r0 :: rs' = rest := congrArg Prod.snd h2
        rcases List.mem_cons.1 hr with hr | hr
        · right
          rw [← hrest, hr]
          exact List.mem_cons_self
        · rcases ih p' rs' hs r hr with h3 | h3
          · exact Or.inl (h3.trans hp)
          · right
            rw [← hrest]
            exact List.mem_cons_of_mem _ h3

theorem metricGo_sp (nw : ℕ) : ∀ (fuel : ℕ) (rows acc : List Chunks) (r : Chunks),
    r ∈ rows ∨ r ∈ acc → Sp (MaskOf nw (metricGo nw fuel rows acc)) (cval nw r) := by
  have base : ∀ (rows acc : List Chunks) (r : Chunks), r ∈ rows ∨ r ∈ acc →
      Sp (MaskOf nw (acc.reverse ++ rows)) (cval nw r) := by
    intro rows acc r hr
    apply Sp.of_mem
    refine ⟨r, ?_, rfl⟩
    rcases hr with hr | hr
    · exact List.mem_append_right _ hr
    · exact List.mem_append_left _ (List.mem_reverse.2 hr)
  intro fuel
  induction fuel with
  | zero =>
    intro rows acc r hr
    exact base rows acc r hr
  | succ fuel ih =>
    intro rows acc r hr
    cases hb : bestPos nw rows with
    | none =>
      have h1 : metricGo nw (fuel + 1) rows acc = acc.reverse ++ rows := by
        rw [metricGo, hb]
      rw [h1]
      exact base rows acc r hr
    | some π =>
      cases hs : splitFirst π rows with
      | none =>
        have h1 : metricGo nw (fuel + 1) rows acc = acc.reverse ++ rows := by
          rw [metricGo, hb]
          show (match splitFirst π rows with
            | none => acc.reverse ++ rows
            | some (p, rest) =>
              metricGo nw fuel (rest.map fun r => if cbit r π then cxor nw r p else r)
                (p :: acc)) = _
          rw [hs]
        rw [h1]
        exact base rows acc r hr
      | some pr =>
        obtain ⟨p, rest⟩ := pr
        have h1 : metricGo nw (fuel + 1) rows acc =
            metricGo nw fuel (rest.map fun r => if cbit r π then cxor nw r p else r)
              (p :: acc) := by
          rw [metricGo, hb]
          show (match splitFirst π rows with
            | none => acc.reverse ++ rows
            | some (p, rest) =>
              metricGo nw fuel (rest.map fun r => if cbit r π then cxor nw r p else r)
                (p :: acc)) = _
          rw [hs]
        rw [h1]
        have hp := ih (rest.map fun r => if cbit r π then cxor nw r p else r) (p :: acc) p
          (Or.inr List.mem_cons_self)
        rcases hr with hr | hr
        · rcases splitFirst_mem rows p rest hs r hr with h2 | h2
          · rw [h2]
            exact hp
          · have hmem : (if cbit r π then cxor nw r p else r) ∈
                rest.map fun r => if cbit r π then cxor nw r p else r :=
              List.mem_map.2 ⟨r, h2, rfl⟩
            have h3 := ih _ (p :: acc) _ (Or.inl hmem)
            by_cases hc : cbit r π = true
            · rw [ite_eq_left hc, cval_cxor] at h3
              have h4 := Sp.xor h3 hp
              rw [xor_xor_cancel] at h4
              exact h4
            · rw [ite_eq_right hc] at h3
              exact h3
        · exact ih _ (p :: acc) r (Or.inr (List.mem_cons_of_mem _ hr))

theorem metric_sp (nw : ℕ) (rows : List Chunks) (r : Chunks) (hr : r ∈ rows) :
    Sp (MaskOf nw (metric nw rows)) (cval nw r) :=
  metricGo_sp nw rows.length rows [] r (Or.inl hr)

/-! ### `lowBits` -/

theorem testBit_lowBits (n w i : ℕ) : (lowBits n w).testBit i = (decide (i < n) && w.testBit i) := by
  unfold lowBits
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < n
  · rw [decide_eq_true h, decide_eq_false (show ¬i ≥ n by omega), Bool.false_and, Bool.true_and,
      Bool.xor_false]
  · rw [decide_eq_false h, decide_eq_true (show i ≥ n by omega), Bool.true_and, Bool.false_and,
      show n + (i - n) = i by omega, Bool.xor_self]

theorem lowBits_lt (n w : ℕ) : lowBits n w < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_lowBits, decide_eq_false (by omega), Bool.false_and]

theorem lowBits_xor (n a b : ℕ) : lowBits n (a ^^^ b) = lowBits n a ^^^ lowBits n b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_lowBits, testBit_lowBits, testBit_lowBits, Nat.testBit_xor]
  cases decide (i < n) <;> rfl

theorem lowBits_of_lt {n z : ℕ} (h : z < 2 ^ n) : lowBits n z = z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lowBits]
  by_cases hi : i < n
  · rw [decide_eq_true hi, Bool.true_and]
  · rw [decide_eq_false hi, Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-! ### Classes and counters -/

theorem shiftRight_xor_cancel (y a n : ℕ) : ((y ^^^ a) >>> n) ^^^ (a >>> n) = y >>> n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_xor]
  cases y.testBit (n + i) <;> cases a.testBit (n + i) <;> rfl

/-- Every sum of label pivots occurs in the list of classes, as its label and its word. -/
theorem mem_classList {n nw : ℕ} (hpow : (2 : ℕ) ^ n ≤ 2 ^ (60 * nw)) :
    ∀ (L : List ℕ) (y : ℕ), Sp (fun a => a ∈ L) y →
      ∃ e ∈ classList nw (L.map fun p => (p >>> n, toChunks nw (lowBits n p))),
        e.1 = y >>> n ∧ cval nw e.2 = lowBits n y := by
  intro L
  induction L with
  | nil =>
    intro y hy
    rw [Sp.eq_zero_of_empty (fun _ h => absurd h List.not_mem_nil) hy]
    refine ⟨(0, #[]), List.mem_singleton.2 rfl, (Nat.zero_shiftRight n).symm, ?_⟩
    show cval nw #[] = lowBits n 0
    rw [cval_empty, lowBits_of_lt (Nat.two_pow_pos n)]
  | cons a L ih =>
    intro y hy
    have h1 : Sp (fun x => x ∈ L ∨ x = a) y := by
      apply Sp.mono _ hy
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx
    have hdef : classList nw ((a :: L).map fun p => (p >>> n, toChunks nw (lowBits n p))) =
        classList nw (L.map fun p => (p >>> n, toChunks nw (lowBits n p))) ++
          (classList nw (L.map fun p => (p >>> n, toChunks nw (lowBits n p)))).map
            fun e => (e.1 ^^^ (a >>> n), cxor nw e.2 (toChunks nw (lowBits n a))) := rfl
    rw [hdef]
    rcases Sp.insert_cases h1 with h2 | h2
    · obtain ⟨e, he, h3, h4⟩ := ih y h2
      exact ⟨e, List.mem_append_left _ he, h3, h4⟩
    · obtain ⟨e, he, h3, h4⟩ := ih _ h2
      refine ⟨(e.1 ^^^ (a >>> n), cxor nw e.2 (toChunks nw (lowBits n a))),
        List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩), ?_, ?_⟩
      · show e.1 ^^^ (a >>> n) = y >>> n
        rw [h3, shiftRight_xor_cancel]
      · show cval nw (cxor nw e.2 (toChunks nw (lowBits n a))) = lowBits n y
        rw [cval_cxor, h4, cval_toChunks (Nat.lt_of_lt_of_le (lowBits_lt n a) hpow), lowBits_xor,
          xor_xor_cancel]

theorem stats_add_bad (a b : Stats) : (a + b).bad = a.bad + b.bad := rfl

theorem foldl_stats_bad {α : Type} (g : α → Stats) : ∀ (L : List α) (s : Stats),
    (L.foldl (fun acc a => acc + g a) s).bad = 0 → s.bad = 0 ∧ ∀ a ∈ L, (g a).bad = 0 := by
  intro L
  induction L with
  | nil =>
    intro s h
    exact ⟨h, fun a ha => absurd ha List.not_mem_nil⟩
  | cons x L ih =>
    intro s h
    obtain ⟨h1, h2⟩ := ih (s + g x) h
    rw [stats_add_bad] at h1
    refine ⟨by omega, ?_⟩
    intro a ha
    rcases List.mem_cons.1 ha with ha | ha
    · rw [ha]
      omega
    · exact h2 a ha

/-! ### One rectangle -/

theorem leaf_sound {W nw : ℕ} {chQ : Chain} {chF : Thunk Chain} {e : ℕ × Chunks}
    (h : (leafStats W nw chQ chF e).bad = 0) :
    e.1 = 0 ∨ cosetQ W nw chQ e.2 qLimit ≠ 0 ∨ cosetF W nw chF.get e.2 0 ≠ 0 := by
  by_cases hl : (e.1 == 0) = true
  · exact Or.inl (beq_iff_eq.1 hl)
  · right
    cases hq : cosetQ W nw chQ e.2 qLimit with
    | succ r => exact Or.inl (Nat.succ_ne_zero r)
    | zero =>
      right
      cases hf : cosetF W nw chF.get e.2 0 with
      | succ r => exact Nat.succ_ne_zero r
      | zero =>
        exfalso
        have h1 : leafStats W nw chQ chF e = { bad := 1, classes := 1 } := by
          unfold leafStats
          rw [ite_eq_right hl]
          show (match cosetQ W nw chQ e.2 qLimit with
            | r + 1 => ({ classes := 1, qnodes := qLimit - r } : Stats)
            | 0 =>
              match cosetF W nw chF.get e.2 0 with
              | r + 1 => { classes := 1, qnodes := qLimit, cuts := 1, fnodes := r + 1 }
              | 0 => { bad := 1, classes := 1 }) = _
          rw [hq]
          show (match cosetF W nw chF.get e.2 0 with
              | r + 1 => ({ classes := 1, qnodes := qLimit, cuts := 1, fnodes := r + 1 } : Stats)
              | 0 => { bad := 1, classes := 1 }) = _
          rw [hf]
        rw [h1] at h
        exact absurd h (by decide)

theorem lt_of_shiftRight_eq_zero {y n : ℕ} (h : y >>> n = 0) : y < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have h1 := Nat.testBit_shiftRight (i := n) (j := i - n) y
  rw [h, Nat.zero_testBit, show n + (i - n) = i by omega] at h1
  exact h1.symm

theorem mem_labsOf {m : ℕ} {piv : Array ℕ} {a : ℕ} : a ∈ labsOf m piv ↔ PivBelow piv m a := by
  unfold labsOf PivBelow
  rw [List.mem_filter, List.mem_map, bne_iff_ne]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hne⟩
    exact ⟨hne, j, List.mem_range.1 hj, rfl⟩
  · rintro ⟨hne, j, hj, rfl⟩
    exact ⟨⟨j, List.mem_range.2 hj, rfl⟩, hne⟩

/-- The test of one rectangle.  If it reports nothing bad: the state did not fail, and every sum
`y` of label pivots plus a sum `z` of outputs either has `y` below `2 ^ n` (label zero) or has
more than `W` bits below `n`. -/
theorem inspect_sound {W n m nw : ℕ} {st : St} (hn : n ≤ 60 * nw) (hinv : Inv n st)
    (h : (inspect W n m nw st).bad = 0) :
    st.bad = false ∧ ∀ y z, Sp (PivBelow st.piv m) y → Sp (fun a => a ∈ st.outs) z →
      y < 2 ^ n ∨ W < cntR (fun i => (lowBits n y ^^^ z).testBit i) (60 * nw) := by
  have hpow : (2 : ℕ) ^ n ≤ 2 ^ (60 * nw) := Nat.pow_le_pow_right (by decide) hn
  by_cases hb : st.bad = true
  · exfalso
    have h1 : inspect W n m nw st = { bad := 1 } := by
      unfold inspect
      rw [ite_eq_left hb]
    rw [h1] at h
    exact absurd h (by decide)
  · refine ⟨Bool.eq_false_iff.2 hb, ?_⟩
    intro y z hy hz
    have hy' : Sp (fun a => a ∈ labsOf m st.piv) y := Sp.mono (fun a ha => mem_labsOf.2 ha) hy
    by_cases he : (labsOf m st.piv).isEmpty = true
    · left
      have hnil : labsOf m st.piv = [] := List.isEmpty_iff.1 he
      rw [hnil] at hy'
      rw [Sp.eq_zero_of_empty (fun _ h => absurd h List.not_mem_nil) hy']
      exact Nat.two_pow_pos n
    · have h1 : (inspect W n m nw st).bad =
          ((classList nw ((labsOf m st.piv).map fun p => (p >>> n, toChunks nw (lowBits n p)))).foldl
            (fun acc e => acc + leafStats W nw (mkChain nw (st.outs.map (toChunks nw)))
              (Thunk.mk fun _ => mkChain nw (metric nw (st.outs.map (toChunks nw)).reverse)) e)
            {}).bad := by
        unfold inspect
        rw [ite_eq_right hb]
        show (if (labsOf m st.piv).isEmpty = true then ({ rects := 1 } : Stats) else _).bad = _
        rw [ite_eq_right he]
      rw [h1] at h
      obtain ⟨-, h2⟩ := foldl_stats_bad _ _ _ h
      obtain ⟨e, he', hlab, hword⟩ := mem_classList hpow _ y hy'
      have h3 := h2 e he'
      have hout : ∀ o ∈ st.outs, cval nw (toChunks nw o) = o := fun o ho =>
        cval_toChunks (Nat.lt_of_lt_of_le (hinv.outs o ho) hpow)
      rcases leaf_sound h3 with h4 | h4 | h4
      · left
        rw [hlab] at h4
        exact lt_of_shiftRight_eq_zero h4
      · right
        have hz' : Sp (MaskOf nw (st.outs.map (toChunks nw))) z := by
          apply Sp.mono _ hz
          intro o ho
          exact ⟨toChunks nw o, List.mem_map.2 ⟨o, ho, rfl⟩, hout o ho⟩
        have h5 := cosetQ_sound W nw _ _ _ h4 z hz'
        rw [hword] at h5
        exact h5
      · right
        have hz' : Sp (MaskOf nw (metric nw (st.outs.map (toChunks nw)).reverse)) z := by
          apply Sp.trans _ hz
          intro o ho
          have hmem : toChunks nw o ∈ (st.outs.map (toChunks nw)).reverse :=
            List.mem_reverse.2 (List.mem_map.2 ⟨o, ho, rfl⟩)
          have h6 := metric_sp nw _ _ hmem
          rw [hout o ho] at h6
          exact h6
        have h5 := cosetF_sound W nw _ _ _ h4 z hz'
        rw [hword] at h5
        exact h5

end QEDVerify.Check29
