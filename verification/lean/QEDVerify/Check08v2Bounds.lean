/-
Verified checker, generation 2: the bounds inside one cell (C8-R13 (b), C8-R14).

`cellLB2_le`: for a duplicate-free slice word `T` with syndrome `x` in a cell, the number
`cellLBAt` computed from `x` is at most `|T|`:
* every unsatisfied row that no column joins to another unsatisfied row ("isolated") needs a
  column that covers no other unsatisfied row, and the remaining rows need one column per `cw`
  rows (`iso_bound`);
* if all columns have even weight in the cell, `x` has an even number of rows
  (`even_sigCell`), so an odd `x` has no word at all.
-/
import QEDVerify.Check08v2Kernel

namespace QEDVerify.Check08v2

open QEDVerify QEDVerify.Check08

/-! ### Parity of the number of bits -/

theorem card_bitSet_xor_add (a b : ℕ) :
    (bitSet (a ^^^ b)).card + 2 * (bitSet (a &&& b)).card = (bitSet a).card + (bitSet b).card := by
  have h1 : bitSet (a ^^^ b) = (bitSet a \ bitSet b) ∪ (bitSet b \ bitSet a) := by
    ext i
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, mem_bitSet, mem_bitSet, mem_bitSet,
      Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;> simp
  have h2 : Disjoint (bitSet a \ bitSet b) (bitSet b \ bitSet a) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    exact (Finset.mem_sdiff.1 hq').2 (Finset.mem_sdiff.1 hq).1
  have h3 := Finset.card_sdiff_add_card_inter (bitSet a) (bitSet b)
  have h4 := Finset.card_sdiff_add_card_inter (bitSet b) (bitSet a)
  have h5 : bitSet b ∩ bitSet a = bitSet a ∩ bitSet b := Finset.inter_comm _ _
  have h6 : bitSet (a &&& b) = bitSet a ∩ bitSet b := by
    ext i
    rw [Finset.mem_inter, mem_bitSet, mem_bitSet, mem_bitSet, Nat.testBit_and, Bool.and_eq_true]
  rw [h5] at h4
  rw [h1, Finset.card_union_of_disjoint h2, h6]
  omega

theorem even_sigCell (t : SliceTab) (e : ℕ) : ∀ T : List ℕ,
    (∀ l ∈ T, (bitSet (t.c l e)).card % 2 = 0) → (bitSet (sigCell t T e)).card % 2 = 0 := by
  intro T
  induction T with
  | nil =>
    intro _
    rw [sigCell_nil, bitSet_zero, Finset.card_empty]
  | cons x r ih =>
    intro h
    have h1 := card_bitSet_xor_add (t.c x e) (sigCell t r e)
    have h2 := h x List.mem_cons_self
    have h3 := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rw [sigCell_cons]
    omega

/-! ### Counting the isolated rows -/

theorem isoCount_eq (adjE : Array ℕ) (x : ℕ) : ∀ (f y : ℕ), popc f y < f →
    isoCount adjE x f y = ((bitSet y).filter fun b => adjE.getD b 0 &&& x = 0).card := by
  intro f
  induction f with
  | zero =>
    intro y h
    exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro y h
    by_cases hy : y = 0
    · subst hy
      simp only [isoCount, ↓reduceIte]
      rw [bitSet_zero]
      rfl
    · obtain ⟨h1, h2⟩ := bitSet_clear hy
      rw [popc_succ_ne hy] at h
      have hdef : isoCount adjE x (f + 1) y =
          (if adjE.getD y.log2 0 &&& x = 0 then 1 else 0) +
            isoCount adjE x f (y ^^^ (1 <<< y.log2)) := by
        simp only [isoCount, hy, ↓reduceIte]
      rw [hdef, ih _ (by omega), h2, Finset.filter_insert]
      by_cases hc : adjE.getD y.log2 0 &&& x = 0
      · rw [ite_eq_left hc, ite_eq_left hc, Finset.card_insert_of_notMem]
        · omega
        · intro hm
          exact h1 (Finset.mem_filter.1 hm).1
      · rw [ite_eq_right hc, ite_eq_right hc]
        omega

/-- **Isolated-odd bound (C8-R14).**  `T` is a duplicate-free family of columns whose sum is
`x`; `cw` bounds the column weights; whenever a column contains the rows `b ≠ u`, row `u` is in
`adj b`.  Then `T` has at least `i + ⌈(n - i) / cw⌉` columns, where `n` is the number of rows of
`x` and `i` the number of those rows `b` with `adj b ∩ x = ∅`. -/
theorem iso_bound (t : SliceTab) (e cw : ℕ) (adj : ℕ → ℕ) (T : List ℕ) (hnd : T.Nodup)
    (hcw : ∀ l ∈ T, (bitSet (t.c l e)).card ≤ cw)
    (hadj : ∀ l ∈ T, ∀ b u, (t.c l e).testBit b = true → (t.c l e).testBit u = true → u ≠ b →
      (adj b).testBit u = true) :
    ((bitSet (sigCell t T e)).filter fun b => adj b &&& sigCell t T e = 0).card +
      ((bitSet (sigCell t T e)).card -
        ((bitSet (sigCell t T e)).filter fun b => adj b &&& sigCell t T e = 0).card + cw - 1) / cw
      ≤ T.length := by
  classical
  generalize hx : sigCell t T e = x
  generalize hI : ((bitSet x).filter fun b => adj b &&& x = 0) = I
  have hIO : I ⊆ bitSet x := by
    rw [← hI]
    exact Finset.filter_subset _ _
  -- a column through an isolated row meets `x` only there
  have honly : ∀ l ∈ T, ∀ b ∈ I, (t.c l e).testBit b = true →
      ∀ u, (t.c l e).testBit u = true → x.testBit u = true → u = b := by
    intro l hl b hb hlb u hlu hxu
    by_contra hne
    have h1 := hadj l hl b u hlb hlu hne
    rw [← hI] at hb
    have h2 : adj b &&& x = 0 := (Finset.mem_filter.1 hb).2
    have h3 : (adj b &&& x).testBit u = true := by
      rw [Nat.testBit_and, h1, hxu]
      rfl
    rw [h2, Nat.zero_testBit] at h3
    exact Bool.noConfusion h3
  -- the two kinds of columns
  let A := T.toFinset.filter fun l => ∃ b ∈ I, (t.c l e).testBit b = true
  let B := T.toFinset.filter fun l => ¬ ∃ b ∈ I, (t.c l e).testBit b = true
  have hAB : A.card + B.card = T.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_filter_add_card_filter_not (s := T.toFinset)
      (fun l => ∃ b ∈ I, (t.c l e).testBit b = true)
  -- every row of `x` lies in a column of `T`
  have hcover : ∀ b ∈ bitSet x, ∃ l ∈ T, (t.c l e).testBit b = true := by
    intro b hb
    rw [← hx] at hb
    exact testBit_sigCell_exists t e b T (mem_bitSet.1 hb)
  -- the isolated rows need `|I|` columns of the first kind
  have hIA : I.card ≤ A.card := by
    have hsub : I ⊆ A.biUnion fun l => bitSet (t.c l e) ∩ I := by
      intro b hb
      obtain ⟨l, hl, hlb⟩ := hcover b (hIO hb)
      rw [Finset.mem_biUnion]
      refine ⟨l, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hl, b, hb, hlb⟩, ?_⟩
      exact Finset.mem_inter.2 ⟨mem_bitSet.2 hlb, hb⟩
    have hone : ∀ l ∈ A, (bitSet (t.c l e) ∩ I).card ≤ 1 := by
      intro l hl
      obtain ⟨hlT, b0, hb0, hlb0⟩ := Finset.mem_filter.1 hl
      rw [Finset.card_le_one]
      intro u hu u' hu'
      obtain ⟨hu1, hu2⟩ := Finset.mem_inter.1 hu
      obtain ⟨hu1', hu2'⟩ := Finset.mem_inter.1 hu'
      have e1 := honly l (List.mem_toFinset.1 hlT) b0 hb0 hlb0 u (mem_bitSet.1 hu1)
        (mem_bitSet.1 (hIO hu2))
      have e2 := honly l (List.mem_toFinset.1 hlT) b0 hb0 hlb0 u' (mem_bitSet.1 hu1')
        (mem_bitSet.1 (hIO hu2'))
      rw [e1, e2]
    calc I.card ≤ (A.biUnion fun l => bitSet (t.c l e) ∩ I).card := Finset.card_le_card hsub
      _ ≤ ∑ l ∈ A, (bitSet (t.c l e) ∩ I).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ A, 1 := Finset.sum_le_sum hone
      _ = A.card := by simp
  -- the other rows need one column of the second kind per `cw` rows
  have hOB : (bitSet x).card - I.card ≤ cw * B.card := by
    have hsub : bitSet x \ I ⊆ B.biUnion fun l => bitSet (t.c l e) ∩ bitSet x := by
      intro b hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.1 hb
      obtain ⟨l, hl, hlb⟩ := hcover b hb1
      rw [Finset.mem_biUnion]
      refine ⟨l, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hl, ?_⟩, ?_⟩
      · rintro ⟨b0, hb0, hlb0⟩
        have e1 := honly l hl b0 hb0 hlb0 b hlb (mem_bitSet.1 hb1)
        rw [e1] at hb2
        exact hb2 hb0
      · exact Finset.mem_inter.2 ⟨mem_bitSet.2 hlb, hb1⟩
    have hle : ∀ l ∈ B, (bitSet (t.c l e) ∩ bitSet x).card ≤ cw := by
      intro l hl
      exact le_trans (Finset.card_le_card Finset.inter_subset_left)
        (hcw l (List.mem_toFinset.1 (Finset.mem_filter.1 hl).1))
    have h1 : (bitSet x \ I).card ≤ cw * B.card := by
      calc (bitSet x \ I).card
          ≤ (B.biUnion fun l => bitSet (t.c l e) ∩ bitSet x).card := Finset.card_le_card hsub
        _ ≤ ∑ l ∈ B, (bitSet (t.c l e) ∩ bitSet x).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ B, cw := Finset.sum_le_sum hle
        _ = cw * B.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h2 := Finset.card_sdiff_add_card_eq_card hIO
    omega
  -- arithmetic
  rcases Nat.eq_zero_or_pos cw with h0 | hpos
  · rw [h0, Nat.div_zero]
    omega
  · have h3 : (B.card + 1) * cw = cw * B.card + cw := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have h2 : ((bitSet x).card - I.card + cw - 1) / cw < B.card + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos, h3]
      omega
    omega

/-! ### Facts about the tables, from `chkAdj` and `chkCols` -/

theorem popc_col {c : Ctx} (h : chkCols c = true) {v e l : ℕ} (hv : v < c.NS)
    (he : e < (c.tab v).E) (hl : l < (c.tab v).nQ) :
    popc 64 ((c.tab v).c l e) = (bitSet ((c.tab v).c l e)).card ∧
      (c.tab v).c l e >>> ((c.tab v).rowsAt e).size = 0 := by
  unfold chkCols at h
  have h0 := Bridge.allR_iff.1 h v hv
  have h1 := Bridge.allR_iff.1 h0 e he
  have h2 := Bridge.allR_iff.1 h1 l hl
  obtain ⟨h3, -⟩ := Bridge.and_true' h2
  obtain ⟨h4, -⟩ := Bridge.and_true' h3
  obtain ⟨h5, hC⟩ := Bridge.and_true' h4
  obtain ⟨hA, hB⟩ := Bridge.and_true' h5
  have hB' : popc 64 ((c.tab v).c l e) ≤ (c.tab v).cwAt e := of_decide_eq_true hB
  have hC' : (c.tab v).cwAt e < 64 := of_decide_eq_true hC
  exact ⟨popc_eq_card 64 _ (by omega), beq_iff_eq.1 hA⟩

theorem adj_facts {c : Ctx2} (h : chkAdj c = true) (hcols : chkCols c.base = true) {v e l : ℕ}
    (hv : v < c.base.NS) (he : e < (c.base.tab v).E) (hl : l < (c.base.tab v).nQ) :
    (c.evenAt v e = true → (bitSet ((c.base.tab v).c l e)).card % 2 = 0) ∧
      ∀ b u, ((c.base.tab v).c l e).testBit b = true → ((c.base.tab v).c l e).testBit u = true →
        u ≠ b → ((c.adjAt v e).getD b 0).testBit u = true := by
  unfold chkAdj at h
  have h0 := Bridge.allR_iff.1 h v hv
  have h1 := Bridge.allR_iff.1 h0 e he
  have h2 := Bridge.allR_iff.1 h1 l hl
  obtain ⟨h3, h4⟩ := Bridge.and_true' h2
  obtain ⟨hp, hs⟩ := popc_col hcols hv he hl
  constructor
  · intro hev
    rw [← hp]
    exact beq_iff_eq.1 (Bridge.not_or h3 hev)
  · intro b u hb hu hne
    have hlt : b < ((c.base.tab v).rowsAt e).size := by
      by_contra hcon
      have h6 := Bridge.testBit_of_shiftRight_zero hs (Nat.le_of_not_lt hcon)
      rw [hb] at h6
      exact Bool.noConfusion h6
    have h5 := beq_iff_eq.1 (Bridge.not_or (Bridge.allR_iff.1 h4 b hlt) hb)
    have h6 := congrArg (fun y => y.testBit u) h5
    simp only [Nat.testBit_or, hu, Bool.true_or] at h6
    have h7 : (1 <<< b).testBit u = false := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      exact decide_eq_false (fun hbu => hne hbu.symm)
    rw [h7, Bool.or_false] at h6
    exact h6.symm

/-! ### The bound of the checker -/

/-- The cell bound is valid for every duplicate-free word of the slice with that syndrome. -/
theorem cellLB2_le {c : Ctx2} (hadj : chkAdj c = true) (hcols : chkCols c.base = true) {v e : ℕ}
    (hv : v < c.base.NS) (he : e < (c.base.tab v).E) (T : List ℕ) (hnd : T.Nodup)
    (hT : ∀ l ∈ T, l < (c.base.tab v).nQ) :
    cellLBAt c v e (sigCell (c.base.tab v) T e) ≤ T.length := by
  unfold cellLBAt cellLB2
  split
  · exact Nat.zero_le _
  · rename_i h64
    have hpe : popc 64 (sigCell (c.base.tab v) T e) = (bitSet (sigCell (c.base.tab v) T e)).card :=
      popc_eq_card 64 _ (by omega)
    split
    · rename_i hodd
      exfalso
      obtain ⟨hev, hod⟩ := Bridge.and_true' hodd
      have h1 := even_sigCell (c.base.tab v) e T
        (fun l hl => (adj_facts hadj hcols hv he (hT l hl)).1 hev)
      rw [hpe] at hod
      have h2 := beq_iff_eq.1 hod
      omega
    · rw [isoCount_eq _ _ 64 _ (by omega), hpe]
      exact iso_bound (c.base.tab v) e _ (fun b => (c.adjAt v e).getD b 0) T hnd
        (fun l hl => (cols_all hcols hv he (hT l hl)).1)
        (fun l hl => (adj_facts hadj hcols hv he (hT l hl)).2)

theorem stopRule2_false {c : Ctx2} (hadj : chkAdj c = true) (hcols : chkCols c.base = true)
    {v : ℕ} (hv : v < c.base.NS) (K : List ℕ) (hK : ∀ e ∈ K, e < (c.base.tab v).E)
    (sig : Array ℕ) (left : ℕ) (T : List ℕ) (hnd : T.Nodup)
    (hT : ∀ l ∈ T, l < (c.base.tab v).nQ) (hlen : T.length ≤ left)
    (hcl : ∀ e ∈ K, sig.getD e 0 = sigCell (c.base.tab v) T e) :
    stopRule2 c v K sig left = false := by
  cases h : stopRule2 c v K sig left with
  | false => rfl
  | true =>
    exfalso
    unfold stopRule2 at h
    obtain ⟨e, he, hlt⟩ := List.any_eq_true.1 h
    have hlt' : left < cellLBAt c v e (sig.getD e 0) := of_decide_eq_true hlt
    rw [hcl e he] at hlt'
    have h1 := cellLB2_le hadj hcols hv (hK e he) T hnd hT
    omega

theorem cellFloor2_le {c : Ctx2} (hadj : chkAdj c = true) (hcols : chkCols c.base = true)
    {v e : ℕ} (hv : v < c.base.NS) (he : e < (c.base.tab v).E) (T : List ℕ) (hnd : T.Nodup)
    (hT : ∀ l ∈ T, l < (c.base.tab v).nQ) (hne : 1 ≤ T.length) :
    cellFloor2 c v e (sigCell (c.base.tab v) T e) ≤ T.length := by
  unfold cellFloor2
  split
  · rename_i h0
    split
    · rename_i hnz
      rcases T with _ | ⟨q, _ | ⟨q', r⟩⟩
      · exact absurd hne (Nat.not_succ_le_zero 0)
      · exfalso
        rw [sigCell_cons, sigCell_nil, Nat.xor_zero] at h0
        exact (cols_all hcols hv he (hT q List.mem_cons_self)).2.1 hnz h0
      · simp only [List.length_cons]
        omega
    · exact hne
  · exact cellLB2_le hadj hcols hv he T hnd hT

theorem slFloor2_le {c : Ctx2} (hadj : chkAdj c = true) (hcols : chkCols c.base = true)
    {X : ℕ → List ℕ} {unf : List UEnt} {syn : List (ℕ × Array ℕ)} {u : ℕ} (hu : u < c.base.NS)
    (hnd : (X u).Nodup) (hlt : ∀ l ∈ X u, l < (c.base.tab u).nQ) (hne : 1 ≤ (X u).length)
    (htg : ∀ e ∈ knownCells c.base unf u,
      tgtAt c.base syn u e = sigCell (c.base.tab u) (X u) e) :
    slFloor2 c unf syn u ≤ (X u).length := by
  unfold slFloor2
  apply foldl_max_le (fun e => cellFloor2 c u e (tgtAt c.base syn u e)) _ _ _ hne
  intro e he
  show cellFloor2 c u e (tgtAt c.base syn u e) ≤ (X u).length
  rw [htg e he]
  exact cellFloor2_le hadj hcols hu (mem_knownCells.1 he).1 _ hnd hlt hne

end QEDVerify.Check08v2
