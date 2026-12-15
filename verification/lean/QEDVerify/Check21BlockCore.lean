/-
Check21: the core theorem of one block (`block_core`).
-/
import QEDVerify.Check21Core

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

/-- A XOR of pivots with no bit at any pivot position is zero. -/
theorem ech_zero {L : ℕ} {piv : Array ℕ}
    (hech : ∀ j, piv.getD j 0 ≠ 0 → 2 ^ (L + j) ≤ piv.getD j 0 ∧ piv.getD j 0 < 2 ^ (L + j + 1))
    {y : ℕ} (hy : Sp (PivSet piv) y) (hz : ∀ j, piv.getD j 0 ≠ 0 → y.testBit (L + j) = false) :
    y = 0 := by
  have step : ∀ c, Sp (PivBelow piv c) y → y = 0 := by
    intro c
    induction c with
    | zero =>
      intro h
      exact Sp.eq_zero_of_empty (fun a ⟨_, j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)) h
    | succ c ih =>
      intro h
      apply ih
      have h1 : Sp (fun a => PivBelow piv c a ∨ a = piv.getD c 0) y := by
        apply Sp.mono _ h
        rintro a ⟨hne, j, hj, hja⟩
        by_cases hjc : j = c
        · right; rw [← hja, hjc]
        · left; exact ⟨hne, j, by omega, hja⟩
      rcases Sp.insert_cases h1 with h2 | h2
      · exact h2
      · by_cases hp : piv.getD c 0 = 0
        · rw [hp, Nat.xor_zero] at h2; exact h2
        · exfalso
          have h3 := Sp.lt_two_pow (pivBelow_lt hech c) h2
          have h4 : (y ^^^ piv.getD c 0).testBit (L + c) = false := Nat.testBit_lt_two_pow h3
          rw [Nat.testBit_xor, hz c hp, testBit_pow_lead (hech c hp).1 (hech c hp).2] at h4
          exact absurd h4 (by decide)
  apply step piv.size
  apply Sp.mono _ hy
  rintro a ⟨hne, j, hj⟩
  refine ⟨hne, j, ?_, hj⟩
  exact getD_ne_zero_lt (j := j) (by rw [hj]; exact hne)

/-- The bits of `globOf`: qubit `q` is set iff it is the `i`-th block qubit for a set bit `i`. -/
theorem testBit_globOf {qs : List ℕ} (hnd : qs.Nodup) (x : Chunks) (q : ℕ) :
    (globOf qs x).testBit q = decide (∃ i, i < qs.length ∧ qs.getD i 0 = q ∧ cbit x i = true) := by
  have gen : ∀ k, k ≤ qs.length →
      ((List.range k).foldl
        (fun acc i => if cbit x i then acc ^^^ (1 <<< qs.getD i 0) else acc) 0).testBit q =
        decide (∃ i, i < k ∧ qs.getD i 0 = q ∧ cbit x i = true) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih' := ih (by omega)
      by_cases hc : cbit x k = true
      · rw [if_pos hc, Nat.testBit_xor, ih', testBit_one_shl]
        by_cases hq : q = qs.getD k 0
        · -- no earlier index carries the same qubit
          have hno : ¬ ∃ i, i < k ∧ qs.getD i 0 = q ∧ cbit x i = true := by
            rintro ⟨i, hi, hiq, -⟩
            have hik : i = k := by
              have h1 : qs.getD i 0 = qs[i]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              have h2 : qs.getD k 0 = qs[k]'(by omega) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
              rw [hq, h2] at hiq
              rw [h1] at hiq
              exact (List.Nodup.getElem_inj_iff hnd).1 hiq
            omega
          rw [decide_eq_false hno, decide_eq_true hq]
          symm
          exact decide_eq_true ⟨k, by omega, hq.symm, hc⟩
        · rw [decide_eq_false hq, Bool.xor_false]
          apply decide_eq_decide.2
          constructor
          · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
          · rintro ⟨i, hi, h1, h2⟩
            refine ⟨i, ?_, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
            · exact hi
            · subst hi; exact absurd h1.symm hq
      · rw [if_neg hc, ih']
        apply decide_eq_decide.2
        constructor
        · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          refine ⟨i, ?_, h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · exact hi
          · subst hi; exact absurd h2 hc
  exact gen qs.length le_rfl

theorem sum_range_row {n : ℕ} (v : Fin n → ZMod 2) (r : List ℕ) :
    (∑ q ∈ Finset.range n, if q ∈ r then xAt v q else 0) = parityOn (rowSet n r) v := by
  rw [← Fin.sum_univ_eq_sum_range (fun q => if q ∈ r then xAt v q else 0) n]
  unfold parityOn rowSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  rw [xAt_val]

theorem getD_eq_getElem' {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- **One block.**  Let `v` be a logical operator of weight `≤ W` whose support consists of
qubits of the rows `B` (the block) and of the outside qubits `U`.  Then the signatures of the
reduced rows of `U` XOR to zero, and the coset search started at the XOR of their block parts
returns `0` (it reaches a word of weight `≤ W − |U|` that is not shown to be a stabilizer). -/
theorem block_core {f : CodeFile} {sec : Sec} (hin : checkInput f sec = true) {W : ℕ}
    {B : List ℕ} (hBnd : B.Nodup) (hBlt : ∀ t ∈ B, t < (mkPrep f sec).P)
    {qs : List ℕ} (hqs : qs = B.flatMap (rowAt (hRows f sec)))
    {L : ℕ} (hL : L = qs.length) {nwB : ℕ} (hnw : nwB = L / 60 + 1)
    {st : St}
    (hst : st = ((List.range L).map fun i =>
        (1 <<< i) ^^^ ((mkPrep f sec).scol.getD (qs.getD i 0) 0 <<< L)).foldl
        (St.add L) (St.init (hRows f sec).length))
    (hbad : st.bad = false)
    {comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0}
    {v : Fin f.n → ZMod 2} (hlog : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsLogical v)
    (hwt : wt v ≤ W)
    {U : List ℕ} (hUnd : U.Nodup) (hU : ∀ u ∈ U, u < f.n ∧ xAt v u ≠ 0)
    (hUqs : ∀ u ∈ U, u ∉ qs)
    (hsupp : ∀ q : Fin f.n, v q ≠ 0 → q.val ∈ qs ∨ q.val ∈ U)
    {r : ℕ → ℕ} {fuel : ℕ}
    (hr : ∀ u ∈ U, fullRed2 L st.piv fuel ((mkPrep f sec).scol.getD u 0 <<< L) 0 = some (r u))
    (K : ℕ) :
    xorL (fun u => fold60 K (r u >>> L)) U = 0 ∧ xorL (fun u => r u >>> L) U = 0 ∧
    ∀ x : Chunks, cval nwB x = xorL (fun u => lowBits L (r u)) U →
      dfsS (W - U.length) nwB
        (fun y => inSpan (mkPrep f sec).spiv (globOf qs y ^^^ xorL (fun u => 1 <<< u) U))
        (mkChain nwB (st.outs.map (toChunks nwB))) x 0 = 0 := by
  obtain ⟨hc, hscol, hprim, -, -, -⟩ := checkInput_parts hin
  set sc := (mkPrep f sec).scol with hsc
  have hqsnd : qs.Nodup := by rw [hqs]; exact qs_nodup hc hprim hBnd hBlt
  have hqsn : ∀ q ∈ qs, q < f.n := by
    intro q hq
    rw [hqs, List.mem_flatMap] at hq
    obtain ⟨t, _, hqt⟩ := hq
    exact (rowAt_rows hc sec t).2 q hqt
  have hker : v ∈ kerOf (fun i : Fin (hRows f sec).length => rowSet f.n ((hRows f sec).get i)) := hlog.1
  have hinv : Inv L st := by rw [hst]; exact foldl_add_inv _ _ (inv_init _ _)
  have hpow : (2 : ℕ) ^ L ≤ 2 ^ (60 * nwB) :=
    Nat.pow_le_pow_right (by decide) (by rw [hnw]; omega)
  -- the generator of every qubit: block position (block qubits only) and syndrome column
  set gA : ℕ → ℕ := fun q => (if q ∈ qs then 1 <<< qs.idxOf q else 0) ^^^ (sc.getD q 0 <<< L)
    with hgA
  have hgA_hi : ∀ q, q < f.n → ∀ b, L ≤ b →
      (gA q).testBit b = (decide (b - L < (hRows f sec).length) && (rowAt (hRows f sec) (b - L)).contains q) := by
    intro q hq b hb
    have hlow : (if q ∈ qs then 1 <<< qs.idxOf q else 0).testBit b = false := by
      split_ifs with h
      · rw [testBit_one_shl]
        have h1 : qs.idxOf q < L := by rw [hL]; exact List.idxOf_lt_length_of_mem h
        exact decide_eq_false (by omega)
      · exact Nat.zero_testBit b
    show ((if q ∈ qs then 1 <<< qs.idxOf q else 0) ^^^ (sc.getD q 0 <<< L)).testBit b = _
    rw [Nat.testBit_xor, hlow, Bool.false_xor, Nat.testBit_shiftLeft, decide_eq_true hb,
      Bool.true_and]
    obtain ⟨h1, h2⟩ := scol_facts hscol hq
    by_cases hb' : b - L < (hRows f sec).length
    · rw [h2 _ hb', decide_eq_true hb', Bool.true_and]
    · rw [decide_eq_false hb', Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))
  have hgA_lo : ∀ q, ∀ b, b < L → (gA q).testBit b = decide (q ∈ qs ∧ qs.idxOf q = b) := by
    intro q b hb
    show ((if q ∈ qs then 1 <<< qs.idxOf q else 0) ^^^ (sc.getD q 0 <<< L)).testBit b = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and,
      Bool.xor_false]
    split_ifs with h
    · rw [testBit_one_shl]
      apply decide_eq_decide.2
      exact ⟨fun h' => ⟨h, h'.symm⟩, fun h' => h'.2.symm⟩
    · rw [Nat.zero_testBit]
      exact (decide_eq_false (fun h' => h h'.1)).symm
  -- the local mask of `v`
  set lm := maskX gA v f.n with hlm
  have hlm_hi : ∀ b, L ≤ b → lm.testBit b = false := by
    intro b hb
    apply bz_eq_zero
    rw [testBit_maskX]
    by_cases hb' : b - L < (hRows f sec).length
    · have h1 : ∀ q ∈ Finset.range f.n, (if (gA q).testBit b = true then xAt v q else 0) =
          if q ∈ rowAt (hRows f sec) (b - L) then xAt v q else 0 := by
        intro q hq
        rw [hgA_hi q (Finset.mem_range.1 hq) b hb, decide_eq_true hb', Bool.true_and]
        by_cases hm : q ∈ rowAt (hRows f sec) (b - L)
        · rw [if_pos (List.contains_iff_mem.2 hm), if_pos hm]
        · rw [if_neg (fun h => hm (List.contains_iff_mem.1 h)), if_neg hm]
      rw [Finset.sum_congr rfl h1, sum_range_row]
      exact parity_rowAt hker (b - L)
    · apply Finset.sum_eq_zero
      intro q hq
      rw [hgA_hi q (Finset.mem_range.1 hq) b hb, decide_eq_false hb', Bool.false_and]
      rfl
  have hlm_lt : lm < 2 ^ L := Nat.lt_pow_two_of_testBit _ hlm_hi
  have hlm_lo : ∀ b, b < L → (lm.testBit b = true ↔ xAt v (qs.getD b 0) ≠ 0) := by
    intro b hb
    apply bz_true_iff
    rw [testBit_maskX]
    have h1 : ∀ q ∈ Finset.range f.n, (if (gA q).testBit b = true then xAt v q else 0) =
        if q = qs.getD b 0 then xAt v q else 0 := by
      intro q _
      rw [hgA_lo q b hb]
      have hiff : (q ∈ qs ∧ qs.idxOf q = b) ↔ q = qs.getD b 0 := by
        constructor
        · rintro ⟨hq, hi⟩
          rw [← hi, getD_eq_getElem' (List.idxOf_lt_length_of_mem hq), List.getElem_idxOf]
        · rintro rfl
          rw [getD_eq_getElem' (by omega)]
          exact ⟨List.getElem_mem _, hqsnd.idxOf_getElem _ _⟩
      by_cases h : q = qs.getD b 0
      · rw [if_pos (decide_eq_true (hiff.2 h)), if_pos h]
      · rw [if_neg (by rw [decide_eq_false (fun h' => h (hiff.1 h'))]; decide), if_neg h]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    have hmem : qs.getD b 0 ∈ Finset.range f.n := by
      rw [getD_eq_getElem' (by omega)]
      exact Finset.mem_range.2 (hqsn _ (List.getElem_mem _))
    rw [if_pos hmem]
  -- the parts of `v`: block qubits and `U`
  set vB : Fin f.n → ZMod 2 := fun q => if q.val ∈ qs then v q else 0 with hvB
  set vU : Fin f.n → ZMod 2 := fun q => if q.val ∈ U then 1 else 0 with hvU
  have hsplit : v = vB + vU := by
    funext q
    show v q = (if q.val ∈ qs then v q else 0) + (if q.val ∈ U then 1 else 0)
    by_cases h1 : q.val ∈ qs
    · have h2 : q.val ∉ U := fun h => hUqs _ h h1
      rw [if_pos h1, if_neg h2, add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : q.val ∈ U
      · rw [if_pos h2]
        have := (hU _ h2).2
        rw [← xAt_val v q] at *
        exact zmod2_ne_zero.1 this
      · rw [if_neg h2]
        by_contra hv
        rcases hsupp q hv with h | h
        · exact h1 h
        · exact h2 h
  have hMU : maskX gA vU f.n = xorL (fun u => sc.getD u 0 <<< L) U := by
    apply Nat.eq_of_testBit_eq; intro i
    have h1 := testBit_maskX gA vU i f.n
    have h2 := bz_xorL gA i U hUnd
    have h3 : (∑ q ∈ Finset.range f.n, if (gA q).testBit i = true then xAt vU q else 0) =
        ∑ u ∈ U.toFinset, bz ((gA u).testBit i) := by
      have h4 : ∀ q ∈ Finset.range f.n, (if (gA q).testBit i = true then xAt vU q else 0) =
          if q ∈ U.toFinset then bz ((gA q).testBit i) else 0 := by
        intro q hq
        have hq' := Finset.mem_range.1 hq
        have hx : xAt vU q = if q ∈ U then 1 else 0 := by
          unfold xAt; rw [dif_pos hq']
        rw [hx]
        by_cases hu : q ∈ U
        · rw [if_pos hu, if_pos (List.mem_toFinset.2 hu)]
          cases (gA q).testBit i <;> rfl
        · rw [if_neg hu, if_neg (fun h => hu (List.mem_toFinset.1 h))]
          split_ifs <;> rfl
      rw [Finset.sum_congr rfl h4, ← Finset.sum_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨(hU q h).1, h⟩⟩
    have h5 : bz ((maskX gA vU f.n).testBit i) = bz ((xorL gA U).testBit i) := by
      rw [h1, h3, h2]
    have h6 : xorL gA U = xorL (fun u => sc.getD u 0 <<< L) U := by
      have : ∀ U' : List ℕ, (∀ u ∈ U', u ∉ qs) → xorL gA U' = xorL (fun u => sc.getD u 0 <<< L) U' := by
        intro U'
        induction U' with
        | nil => intro _; rfl
        | cons u U' ih =>
          intro h
          show gA u ^^^ xorL gA U' = (sc.getD u 0 <<< L) ^^^ _
          rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
          show ((if u ∈ qs then 1 <<< qs.idxOf u else 0) ^^^ (sc.getD u 0 <<< L)) ^^^ _ = _
          rw [if_neg (h u List.mem_cons_self), Nat.zero_xor]
      exact this U hUqs
    rw [← h6]
    cases ha : (maskX gA vU f.n).testBit i <;> cases hb : (xorL gA U).testBit i <;>
      rw [ha, hb] at h5 <;> first | rfl | exact absurd h5 (by decide)
  -- the block part is a XOR of rows presented to the elimination
  have hrows : ∀ i, i < L → Sp (Gens st) ((1 <<< i) ^^^ (sc.getD (qs.getD i 0) 0 <<< L)) := by
    intro i hi
    have hb' : (((List.range L).map fun i =>
        (1 <<< i) ^^^ (sc.getD (qs.getD i 0) 0 <<< L)).foldl (St.add L)
        (St.init (hRows f sec).length)).bad = false := by rw [← hst]; exact hbad
    have := (foldl_add _ _ hb').2.2 _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    rw [← hst] at this
    exact this
  have hMB : Sp (Gens st) (maskX gA vB f.n) := by
    apply Sp.trans _ (maskX_sp gA vB f.n)
    rintro a ⟨q, hq, hvq, rfl⟩
    have hqs' : q ∈ qs := by
      by_contra h
      apply hvq
      unfold xAt; rw [dif_pos hq]
      show (if q ∈ qs then v ⟨q, hq⟩ else 0) = 0
      rw [if_neg h]
    have hidx := List.idxOf_lt_length_of_mem hqs'
    have hg : gA q = (1 <<< qs.idxOf q) ^^^ (sc.getD (qs.getD (qs.idxOf q) 0) 0 <<< L) := by
      show ((if q ∈ qs then 1 <<< qs.idxOf q else 0) ^^^ (sc.getD q 0 <<< L)) = _
      rw [if_pos hqs', getD_eq_getElem' hidx, List.getElem_idxOf]
    rw [hg]
    exact hrows _ (by omega)
  -- the reduced rows of `U`
  have hrU : ∀ u ∈ U, Sp (PivSet st.piv) ((sc.getD u 0 <<< L) ^^^ r u) ∧
      ∀ j, st.piv.getD j 0 ≠ 0 → (r u).testBit (L + j) = false := by
    intro u hu
    obtain ⟨h1, h2⟩ := fullRed2_spec hinv.ech fuel _ 0 (r u) (hr u hu)
      (fun i hi => absurd hi (by rw [Nat.zero_testBit]; decide))
    rw [Nat.xor_zero] at h1
    exact ⟨h1, h2⟩
  set z0 := xorL r U with hz0
  have hsp : Sp (Gens st) (lm ^^^ z0) := by
    have he : lm ^^^ z0 = maskX gA vB f.n ^^^ xorL (fun u => (sc.getD u 0 <<< L) ^^^ r u) U := by
      rw [hlm, hsplit, maskX_add, hMU, xorL_xor, hz0, Nat.xor_assoc]
    rw [he]
    refine Sp.xor hMB (xorL_sp U fun u hu => Sp.mono (fun a ha => Or.inl ha) (hrU u hu).1)
  obtain ⟨y, z, hy, hz, hyz⟩ := Sp.split hsp
  have hzlt : z < 2 ^ L := Sp.lt_two_pow hinv.outs hz
  have hy0 : y = 0 := by
    apply ech_zero hinv.ech hy
    intro j hj
    have hy' : y = lm ^^^ z0 ^^^ z := by
      rw [hyz]; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases y.testBit i <;> cases z.testBit i <;> rfl
    rw [hy', Nat.testBit_xor, Nat.testBit_xor, hlm_hi _ (Nat.le_add_right _ _),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by decide)
        (Nat.le_add_right _ _))),
      testBit_xorL_false U (fun u hu => (hrU u hu).2 j hj)]
    rfl
  rw [hy0, Nat.zero_xor] at hyz
  have hz0eq : z0 = lm ^^^ z := by
    rw [← hyz]; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases lm.testBit i <;> cases z0.testBit i <;> rfl
  have hz0lt : z0 < 2 ^ L := by rw [hz0eq]; exact Nat.xor_lt_two_pow hlm_lt hzlt
  refine ⟨?_, ?_, ?_⟩
  · -- the signatures
    rw [← fold60_xorL, ← xorL_shiftRight, ← hz0, Nat.shiftRight_eq_div_pow,
      (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos L)).2 hz0lt, fold60_zero]
  · -- the residues
    rw [← xorL_shiftRight, ← hz0, Nat.shiftRight_eq_div_pow,
      (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos L)).2 hz0lt]
  · intro x hx
    by_contra hd
    have hxv : cval nwB x = z0 := by rw [hx, ← xorL_lowBits, ← hz0, lowBits_of_lt hz0lt]
    have hzM : Sp (MaskOf nwB (st.outs.map (toChunks nwB))) z := by
      apply Sp.mono _ hz
      intro o ho
      exact ⟨toChunks nwB o, List.mem_map.2 ⟨o, ho, rfl⟩,
        cval_toChunks (Nat.lt_of_lt_of_le (hinv.outs o ho) hpow)⟩
    have hres := dfsS_sound _ nwB _ _ x 0 hd z hzM
    rw [hxv, hz0eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hres
    -- the weight of the block part
    have hwB : wt (vecOf L lm) + U.length ≤ wt v := by
      classical
      have h1 : (supp (vecOf L lm)).card ≤ ((supp v).filter fun q => q.val ∉ U).card := by
        apply Finset.card_le_card_of_injOn (fun b => (⟨qs.getD b.val 0, by
          rw [getD_eq_getElem' (by rw [← hL]; exact b.isLt)]
          exact hqsn _ (List.getElem_mem _)⟩ : Fin f.n))
        · intro b hb
          have hb' : lm.testBit b.val = true := by
            have := mem_supp.1 hb
            by_contra h
            apply this
            show (if lm.testBit b.val = true then (1 : ZMod 2) else 0) = 0
            rw [if_neg h]
          have hv := (hlm_lo b.val b.isLt).1 hb'
          refine Finset.mem_filter.2 ⟨mem_supp.2 ?_, ?_⟩
          · rw [← xAt_val v]; exact hv
          · intro hU'
            apply hUqs _ hU'
            show qs.getD b.val 0 ∈ qs
            rw [getD_eq_getElem' (by rw [← hL]; exact b.isLt)]
            exact List.getElem_mem _
        · intro b1 _ b2 _ h12
          have h' : qs.getD b1.val 0 = qs.getD b2.val 0 := congrArg Fin.val h12
          rw [getD_eq_getElem' (by rw [← hL]; exact b1.isLt),
            getD_eq_getElem' (by rw [← hL]; exact b2.isLt)] at h'
          exact Fin.ext ((List.Nodup.getElem_inj_iff hqsnd).1 h')
      have h2 : ((supp v).filter fun q => q.val ∈ U).card = U.length := by
        rw [← List.toFinset_card_of_nodup hUnd]
        apply Finset.card_bij (fun q _ => q.val)
        · intro q hq; exact List.mem_toFinset.2 (Finset.mem_filter.1 hq).2
        · intro a _ b _ h; exact Fin.ext h
        · intro u hu
          have hu' := List.mem_toFinset.1 hu
          refine ⟨⟨u, (hU u hu').1⟩, Finset.mem_filter.2 ⟨mem_supp.2 ?_, hu'⟩, rfl⟩
          have := (hU u hu').2
          rw [← xAt_val v]
          exact this
      have h3 := Finset.card_filter_add_card_filter_not (s := supp v) (fun q => q.val ∈ U)
      unfold wt
      omega
    rcases hres with hres | ⟨y', hy', hleaf⟩
    · have := cnt_le_wt (NB := 60 * nwB) hlm_lt
      omega
    · -- the leaf would be the whole of `v`, and it is in the span of the stabilizers
      apply hlog.2
      have hmem := inSpan_sound hleaf
      have hvec : vecOf f.n (globOf qs y' ^^^ xorL (fun u => 1 <<< u) U) ∈ rowSpace (stabs f sec) := by
        apply sp_vecOf_mem _ hmem
        rintro a ⟨row, hrow, rfl⟩
        rw [vecOf_maskOf]
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hrow
        have : indicator (rowSet f.n row) = indicator (stabs f sec ⟨i, hi⟩) := by
          show _ = indicator (rowSet f.n ((sRows f sec).get ⟨i, hi⟩))
          rw [List.get_eq_getElem, hget]
        rw [this]
        exact Submodule.subset_span (s := Set.range fun i => indicator (stabs f sec i)) ⟨⟨i, hi⟩, rfl⟩
      have heq : vecOf f.n (globOf qs y' ^^^ xorL (fun u => 1 <<< u) U) = v := by
        funext q
        show (if (globOf qs y' ^^^ xorL (fun u => 1 <<< u) U).testBit q.val = true
          then (1 : ZMod 2) else 0) = v q
        rw [Nat.testBit_xor, testBit_globOf hqsnd, testBit_xorL_pow U hUnd]
        have hg : (∃ i, i < qs.length ∧ qs.getD i 0 = q.val ∧ cbit y' i = true) ↔
            (q.val ∈ qs ∧ v q ≠ 0) := by
          constructor
          · rintro ⟨i, hi, hiq, hb⟩
            have hb' : lm.testBit i = true := by
              have := testBit_cval y' nwB i
              rw [hy', decide_eq_true (show i < 60 * nwB by rw [hnw, ← hL] at *; omega),
                Bool.true_and, hb] at this
              exact this
            have hv := (hlm_lo i (by rw [hL]; exact hi)).1 hb'
            rw [hiq, xAt_val] at hv
            refine ⟨?_, hv⟩
            rw [← hiq, getD_eq_getElem' hi]
            exact List.getElem_mem _
          · rintro ⟨hq, hv⟩
            refine ⟨qs.idxOf q.val, List.idxOf_lt_length_of_mem hq, ?_, ?_⟩
            · rw [getD_eq_getElem' (List.idxOf_lt_length_of_mem hq), List.getElem_idxOf]
            · have hi := List.idxOf_lt_length_of_mem hq
              have hb : lm.testBit (qs.idxOf q.val) = true := by
                apply (hlm_lo _ (by rw [hL]; exact hi)).2
                rw [getD_eq_getElem' hi, List.getElem_idxOf, xAt_val]
                exact hv
              have := testBit_cval y' nwB (qs.idxOf q.val)
              rw [hy', hb, decide_eq_true (show qs.idxOf q.val < 60 * nwB by
                rw [hnw, ← hL] at *; omega), Bool.true_and] at this
              exact this.symm
        by_cases h1 : q.val ∈ qs
        · have h2 : q.val ∉ U := fun h => hUqs _ h h1
          by_cases hv : v q = 0
          · rw [decide_eq_false (fun h => (hg.1 h).2 hv), decide_eq_false h2, hv]; rfl
          · rw [decide_eq_true (hg.2 ⟨h1, hv⟩), decide_eq_false h2]
            exact (zmod2_ne_zero.1 hv).symm
        · rw [decide_eq_false (fun h => h1 (hg.1 h).1)]
          by_cases h2 : q.val ∈ U
          · rw [decide_eq_true h2]
            have := (hU _ h2).2
            rw [xAt_val] at this
            exact (zmod2_ne_zero.1 this).symm
          · rw [decide_eq_false h2]
            by_contra hv
            rcases hsupp q (fun h => hv (by rw [h]; rfl)) with h | h
            · exact h1 h
            · exact h2 h
      rw [heq] at hvec
      exact hvec

end QEDVerify.Check21
