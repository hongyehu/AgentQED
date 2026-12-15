/-
Check21: lemmas about one block (loops, full reduction, signatures, buckets, the coset search).
-/
import QEDVerify.Check29Sound
import QEDVerify.Check21Cover

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

/-! ### Loops -/

theorem sumUp_bad (f : ℕ → Stats) : ∀ (k : ℕ) (acc : Stats), (sumUp f k acc).bad = 0 →
    acc.bad = 0 ∧ ∀ i, i < k → (f i).bad = 0 := by
  intro k
  induction k with
  | zero => intro acc h; exact ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := ih (acc + f k) h
    rw [stats_add_bad] at h1
    refine ⟨by omega, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact h2 i hi
    · rw [hi]; omega

theorem sumList_bad {α : Type} (f : α → Stats) : ∀ (l : List α) (acc : Stats),
    (sumList f l acc).bad = 0 → acc.bad = 0 ∧ ∀ x ∈ l, (f x).bad = 0 := by
  intro l
  induction l with
  | nil => intro acc h; exact ⟨h, fun x hx => absurd hx List.not_mem_nil⟩
  | cons y l ih =>
    intro acc h
    obtain ⟨h1, h2⟩ := ih (acc + f y) h
    rw [stats_add_bad] at h1
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]; omega
    · exact h2 x hx

/-! ### Bits -/

theorem testBit_pow_lead {k p : ℕ} (h1 : 2 ^ k ≤ p) (h2 : p < 2 ^ (k + 1)) : p.testBit k = true := by
  by_contra hb
  have hb' : p.testBit k = false := Bool.eq_false_iff.2 hb
  have : p < 2 ^ k := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi | hi
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hi))
    · rw [← hi]; exact hb'
  omega

theorem testBit_one_shl (k i : ℕ) : (1 <<< k).testBit i = decide (i = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : i = k
  · simp [h]
  · simp only [h, decide_false]
    exact decide_eq_false (fun h' : k = i => h h'.symm)

/-! ### Full reduction -/

/-- What `fullRed2` gives: `x ⊕ acc ⊕ r` is a XOR of pivots, and `r` has no bit at a pivot
position. -/
theorem fullRed2_spec {L : ℕ} {piv : Array ℕ}
    (hech : ∀ j, piv.getD j 0 ≠ 0 → 2 ^ (L + j) ≤ piv.getD j 0 ∧ piv.getD j 0 < 2 ^ (L + j + 1)) :
    ∀ (fuel x acc r : ℕ), fullRed2 L piv fuel x acc = some r →
      (∀ i, acc.testBit i = true → L ≤ i ∧ piv.getD (i - L) 0 = 0) →
      Sp (PivSet piv) (x ^^^ acc ^^^ r) ∧ ∀ j, piv.getD j 0 ≠ 0 → r.testBit (L + j) = false := by
  intro fuel
  induction fuel with
  | zero => intro x acc r h; exact absurd h (by simp [fullRed2])
  | succ fuel ih =>
    intro x acc r h hacc
    have hdef : fullRed2 L piv (fuel + 1) x acc =
        if x >>> L == 0 then some (x ^^^ acc)
        else if piv.getD (x.log2 - L) 0 != 0 then
          fullRed2 L piv fuel (x ^^^ piv.getD (x.log2 - L) 0) acc
        else fullRed2 L piv fuel (x ^^^ (1 <<< (L + (x.log2 - L))))
          (acc ^^^ (1 <<< (L + (x.log2 - L)))) := rfl
    rw [hdef] at h
    by_cases h0 : (x >>> L == 0) = true
    · rw [if_pos h0] at h
      have hr : r = x ^^^ acc := (Option.some.inj h).symm
      subst hr
      have hx : x < 2 ^ L := by
        have := beq_iff_eq.1 h0
        rw [Nat.shiftRight_eq_div_pow] at this
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos L)).1 this
      refine ⟨by rw [Nat.xor_self]; exact Sp.zero, ?_⟩
      intro j hj
      rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right L j))), Bool.false_xor]
      by_contra hb
      have := (hacc (L + j) (by simpa using hb)).2
      rw [show L + j - L = j by omega] at this
      exact hj this
    · rw [if_neg h0] at h
      by_cases hp : (piv.getD (x.log2 - L) 0 != 0) = true
      · rw [if_pos hp] at h
        obtain ⟨h1, h2⟩ := ih _ acc r h hacc
        refine ⟨?_, h2⟩
        have hpm : Sp (PivSet piv) (piv.getD (x.log2 - L) 0) :=
          Sp.of_mem ⟨by simpa using hp, _, rfl⟩
        have h3 := Sp.xor hpm h1
        have he : piv.getD (x.log2 - L) 0 ^^^ (x ^^^ piv.getD (x.log2 - L) 0 ^^^ acc ^^^ r) =
            x ^^^ acc ^^^ r := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_xor]
          cases (piv.getD (x.log2 - L) 0).testBit i <;> cases x.testBit i <;>
            cases acc.testBit i <;> cases r.testBit i <;> rfl
        rw [he] at h3
        exact h3
      · rw [if_neg hp] at h
        have hp0 : piv.getD (x.log2 - L) 0 = 0 := by simpa using hp
        obtain ⟨h1, h2⟩ := ih _ _ r h (by
          intro i hi
          rw [Nat.testBit_xor, testBit_one_shl] at hi
          by_cases hil : i = L + (x.log2 - L)
          · rw [hil]; exact ⟨Nat.le_add_right _ _, by rw [show L + (x.log2 - L) - L = x.log2 - L by omega]; exact hp0⟩
          · rw [decide_eq_false hil, Bool.xor_false] at hi
            exact hacc i hi)
        refine ⟨?_, h2⟩
        have he : (x ^^^ (1 <<< (L + (x.log2 - L)))) ^^^ (acc ^^^ (1 <<< (L + (x.log2 - L)))) ^^^ r =
            x ^^^ acc ^^^ r := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_xor]
          cases (1 <<< (L + (x.log2 - L))).testBit i <;> cases x.testBit i <;>
            cases acc.testBit i <;> cases r.testBit i <;> rfl
        rw [he] at h1
        exact h1

/-! ### Signatures are linear -/

theorem testBit_M60 (j : ℕ) : (1152921504606846975 : ℕ).testBit j = decide (j < 60) := by
  rw [show (1152921504606846975 : ℕ) = 2 ^ 60 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

theorem rot7_xor (a b : ℕ) : rot7 (a ^^^ b) = rot7 a ^^^ rot7 b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [rot7, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_xor, testBit_M60]
  by_cases h7 : 7 ≤ i
  · have h1 : ¬ (53 + i < 60) := by omega
    simp only [decide_eq_true h7, decide_eq_false h1, Bool.and_false, Bool.or_false, Bool.true_and]
    all_goals (cases a.testBit (i - 7) <;> cases b.testBit (i - 7) <;> cases decide (i < 60) <;> rfl)
  · have h1 : 53 + i < 60 := by omega
    have h2 : i < 60 := by omega
    simp only [show decide (i ≥ 7) = false from decide_eq_false (by omega), decide_eq_true h1,
      Bool.false_and, Bool.false_or, Bool.and_true]
    all_goals (cases a.testBit (53 + i) <;> cases b.testBit (53 + i) <;> rfl)

theorem rot7_zero : rot7 0 = 0 := by decide

theorem fold60_xor : ∀ (k a b : ℕ), fold60 k (a ^^^ b) = fold60 k a ^^^ fold60 k b := by
  intro k
  induction k with
  | zero => intro a b; simp [fold60]
  | succ k ih =>
    intro a b
    show ((a ^^^ b) &&& 1152921504606846975) ^^^ rot7 (fold60 k ((a ^^^ b) >>> 60)) =
      ((a &&& 1152921504606846975) ^^^ rot7 (fold60 k (a >>> 60))) ^^^
        ((b &&& 1152921504606846975) ^^^ rot7 (fold60 k (b >>> 60)))
    have hs : (a ^^^ b) >>> 60 = (a >>> 60) ^^^ (b >>> 60) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
    rw [hs, ih, rot7_xor]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> cases (1152921504606846975 : ℕ).testBit i <;>
      cases (rot7 (fold60 k (a >>> 60))).testBit i <;>
      cases (rot7 (fold60 k (b >>> 60))).testBit i <;> rfl

theorem fold60_zero : ∀ k, fold60 k 0 = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show ((0 : ℕ) &&& 1152921504606846975) ^^^ rot7 (fold60 k (0 >>> 60)) = 0
    rw [Nat.zero_shiftRight, ih, rot7_zero]; rfl

/-! ### Buckets -/

theorem getD_set_list (a : Array (List ℕ)) (i k : ℕ) (v : List ℕ) :
    (a.setIfInBounds i v).getD k [] = if i = k ∧ i < a.size then v else a.getD k [] := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hik : i = k
  · by_cases hlt : i < a.size
    · rw [if_pos hik, if_pos hlt, if_pos ⟨hik, hlt⟩]; rfl
    · have hk : ¬k < a.size := hik ▸ hlt
      rw [if_pos hik, if_neg hlt, if_neg (fun h => hlt h.2),
        Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  · rw [if_neg hik, if_neg (fun h => hik h.1)]

theorem bkey_lt (s : ℕ) : bkey s < HB + 1 := by
  unfold bkey HB
  have := Nat.mod_lt s (show 16381 > 0 by decide)
  omega

theorem mkBuckets_spec (es : Array ℕ) : ∀ (k : ℕ) (bk : Array (List ℕ)), bk.size = HB + 1 →
    (∀ b x, x ∈ bk.getD b [] → x ∈ (mkBuckets es k bk).getD b []) ∧
    ∀ i, i < k → i ∈ (mkBuckets es k bk).getD (bkey (es.getD i 0)) [] := by
  intro k
  induction k with
  | zero => intro bk _; exact ⟨fun b x hx => hx, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro bk hsz
    have hdef : mkBuckets es (k + 1) bk = mkBuckets es k
        (bk.setIfInBounds (bkey (es.getD k 0)) (k :: bk.getD (bkey (es.getD k 0)) [])) := rfl
    rw [hdef]
    have hsz' : (bk.setIfInBounds (bkey (es.getD k 0)) (k :: bk.getD (bkey (es.getD k 0)) [])).size
        = HB + 1 := by rw [Array.size_setIfInBounds, hsz]
    obtain ⟨hmono, hmem⟩ := ih _ hsz'
    have hlt : bkey (es.getD k 0) < bk.size := by rw [hsz]; exact bkey_lt _
    refine ⟨fun b x hx => hmono b x ?_, fun i hi => ?_⟩
    · rw [getD_set_list]
      by_cases hb : bkey (es.getD k 0) = b
      · rw [if_pos ⟨hb, hlt⟩]
        rw [← hb] at hx
        exact List.mem_cons_of_mem _ hx
      · rw [if_neg (fun h => hb h.1)]; exact hx
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact hmem i hi
      · subst hi
        apply hmono
        rw [getD_set_list, if_pos ⟨rfl, hlt⟩]
        exact List.mem_cons_self

/-! ### The coset search -/

theorem dfsS_root {W nw : ℕ} {leafOK : Chunks → Bool} {ch : Chain} {x : Chunks} {acc : ℕ}
    (h : W < cwtAndNot x (topU ch) nw) : dfsS W nw leafOK ch x acc ≠ 0 := by
  cases ch with
  | nil =>
    have h' : W < cwtAndNot x #[] nw := h
    show (if W < cwtAndNot x #[] nw then acc + 1 else if leafOK x then acc + 1 else 0) ≠ 0
    rw [if_pos h']; exact Nat.succ_ne_zero _
  | cons e rest =>
    obtain ⟨s, u⟩ := e
    have h' : W < cwtAndNot x u nw := h
    show (if W < cwtAndNot x u nw then acc + 1 else _) ≠ 0
    rw [if_pos h']; exact Nat.succ_ne_zero _

/-- A nonzero result: every element of `x ⊕ ⟨rows⟩` has more than `W` bits or passes `leafOK`. -/
theorem dfsS_sound (W nw : ℕ) (leafOK : Chunks → Bool) : ∀ (rows : List Chunks) (x : Chunks) (acc : ℕ),
    dfsS W nw leafOK (mkChain nw rows) x acc ≠ 0 → ∀ z, Sp (MaskOf nw rows) z →
      W < cntR (fun i => (cval nw x ^^^ z).testBit i) (60 * nw) ∨
        ∃ y : Chunks, cval nw y = cval nw x ^^^ z ∧ leafOK y = true := by
  intro rows
  induction rows with
  | nil =>
    intro x acc h z hz
    have hz0 := GL_nil hz
    subst hz0
    have h1 : dfsS W nw leafOK (mkChain nw []) x acc =
        if W < cwtAndNot x #[] nw then acc + 1 else if leafOK x then acc + 1 else 0 := rfl
    rw [h1] at h
    by_cases hW : W < cwtAndNot x #[] nw
    · left
      have := frozen_le nw [] x (z := 0) Sp.zero
      exact Nat.lt_of_lt_of_le hW this
    · rw [if_neg hW] at h
      by_cases hl : leafOK x = true
      · right; exact ⟨x, by rw [Nat.xor_zero], hl⟩
      · rw [if_neg hl] at h; exact absurd rfl h
  | cons s rest ih =>
    intro x acc h z hz
    have hch : mkChain nw (s :: rest) =
        (s, cor nw s (topU (mkChain nw rest))) :: mkChain nw rest := rfl
    by_cases hW : W < cwtAndNot x (topU (mkChain nw (s :: rest))) nw
    · left; exact Nat.lt_of_lt_of_le hW (frozen_le nw (s :: rest) x hz)
    · rw [topU_cons] at hW
      rw [hch] at h
      have hdef : dfsS W nw leafOK ((s, cor nw s (topU (mkChain nw rest))) :: mkChain nw rest) x acc =
          if W < cwtAndNot x (cor nw s (topU (mkChain nw rest))) nw then acc + 1
          else match dfsS W nw leafOK (mkChain nw rest) x (acc + 1) with
            | 0 => 0
            | r + 1 => dfsS W nw leafOK (mkChain nw rest) (cxor nw x s) (r + 1) := rfl
      rw [hdef, if_neg hW] at h
      cases hc : dfsS W nw leafOK (mkChain nw rest) x (acc + 1) with
      | zero => rw [hc] at h; exact absurd rfl h
      | succ r =>
        rw [hc] at h
        rcases GL_cons hz with hz' | hz'
        · exact ih x (acc + 1) (by rw [hc]; exact Nat.succ_ne_zero r) z hz'
        · have h2 := ih (cxor nw x s) (r + 1) h _ hz'
          rw [cval_cxor, xor_coset] at h2
          exact h2

theorem cwt3_eq (a b c u : Chunks) (nw : ℕ) :
    ∀ k, k ≤ nw → cwt3 a b c u k = cwtAndNot (cxor nw (cxor nw a b) c) u k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show cwt3 a b c u k + pop60 ((a.getD k 0 ^^^ b.getD k 0 ^^^ c.getD k 0) ^^^
        ((a.getD k 0 ^^^ b.getD k 0 ^^^ c.getD k 0) &&& u.getD k 0)) =
      cwtAndNot (cxor nw (cxor nw a b) c) u k +
        pop60 ((cxor nw (cxor nw a b) c).getD k 0 ^^^
          ((cxor nw (cxor nw a b) c).getD k 0 &&& u.getD k 0))
    have hx : (cxor nw (cxor nw a b) c).getD k 0 = a.getD k 0 ^^^ b.getD k 0 ^^^ c.getD k 0 := by
      unfold cxor
      rw [getD_ofFn, dif_pos (by omega), getD_ofFn, dif_pos (by omega)]
    rw [hx, ih (by omega)]

end QEDVerify.Check21
