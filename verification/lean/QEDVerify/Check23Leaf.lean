/-
Soundness of `check23`, part 8: the input file.  The rows of the file as the sector of
`Basic.lean`, their commutation, the facts `Good` / `GoodCols` derived from `checkInput`, and the
leaf rule (a certified stabilizer inside a least-weight logical is impossible).
-/
import QEDVerify.Check23Vec

namespace QEDVerify.Check23

open QEDVerify

/-- The syndrome rows of sector `sec` of the file, as sets of qubits `Fin f.n`. -/
def rowsC (f : CodeFile) (sec : Sec) : Fin (hRows f sec).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((hRows f sec).get i)

/-- The stabilizer rows of sector `sec` of the file, as sets of qubits `Fin f.n`. -/
def rowsS (f : CodeFile) (sec : Sec) : Fin (sRows f sec).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((sRows f sec).get i)

/-! ### Rows of the file -/

theorem nodup_of_nodupB : ∀ (l : List ℕ), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: r, h => by
    have h' : (!r.contains x && nodupB r) = true := h
    obtain ⟨h1, h2⟩ := and_true' h'
    refine List.nodup_cons.2 ⟨?_, nodup_of_nodupB r h2⟩
    intro hx
    rw [List.contains_iff_mem.2 hx] at h1
    exact Bool.false_ne_true h1

theorem rows_ok {n : ℕ} {rows : List (List ℕ)} (h : rowsOK n rows = true) :
    ∀ r ∈ rows, r.Nodup ∧ ∀ q ∈ r, q < n := by
  intro r hr
  obtain ⟨h1, h2⟩ := and_true' (List.all_eq_true.1 h r hr)
  exact ⟨nodup_of_nodupB r h1, fun q hq => of_decide_eq_true (List.all_eq_true.1 h2 q hq)⟩

theorem commOK_parts {f : CodeFile} (h : commOK f = true) :
    rowsOK f.n f.hx = true ∧ rowsOK f.n f.hz = true ∧
      ∀ r ∈ f.hx, ∀ r' ∈ f.hz, (r.countP fun q => r'.contains q) % 2 = 0 := by
  unfold commOK at h
  obtain ⟨h12, h3⟩ := and_true' h
  obtain ⟨h1, h2⟩ := and_true' h12
  refine ⟨h1, h2, fun r hr r' hr' => ?_⟩
  exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 r hr) r' hr')

theorem hRows_ok {f : CodeFile} (h : commOK f = true) (sec : Sec) :
    ∀ r ∈ hRows f sec, r.Nodup ∧ ∀ q ∈ r, q < f.n := by
  obtain ⟨h1, h2, -⟩ := commOK_parts h
  cases sec
  · exact rows_ok h1
  · exact rows_ok h2

theorem parityOn_indicator' {n : ℕ} (s t : Finset (Fin n)) :
    parityOn s (indicator t) = ((s ∩ t).card : ZMod 2) := by
  unfold parityOn indicator
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem comm_rows {n : ℕ} {a b : List ℕ} (hnd : a.Nodup) (hlt : ∀ q ∈ a, q < n)
    (hcnt : (a.countP fun q => b.contains q) % 2 = 0) :
    parityOn (rowSet n a) (indicator (rowSet n b)) = 0 := by
  rw [parityOn_row hnd hlt _ (fun q => b.contains q)]
  · exact hcnt
  · intro q
    unfold indicator
    by_cases hq : q ∈ rowSet n b
    · rw [if_pos hq]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      exact List.contains_iff_mem.2 (mem_rowSet.1 hq)
    · rw [if_neg hq]
      simp only [ne_eq, not_true_eq_false, false_iff, Bool.not_eq_true]
      cases hc : b.contains q.val
      · rfl
      · exact absurd (mem_rowSet.2 (List.contains_iff_mem.1 hc)) hq

theorem comm_of_commOK {f : CodeFile} (h : commOK f = true) (sec : Sec) :
    ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := commOK_parts h
  have hx := rows_ok h1
  have hz := rows_ok h2
  intro i k
  cases sec with
  | Z =>
    show parityOn (rowSet f.n (f.hx.get i)) (indicator (rowSet f.n (f.hz.get k))) = 0
    exact comm_rows (hx _ (List.get_mem f.hx i)).1 (hx _ (List.get_mem f.hx i)).2
      (h3 _ (List.get_mem f.hx i) _ (List.get_mem f.hz k))
  | X =>
    show parityOn (rowSet f.n (f.hz.get i)) (indicator (rowSet f.n (f.hx.get k))) = 0
    rw [parityOn_indicator', Finset.inter_comm, ← parityOn_indicator']
    exact comm_rows (hx _ (List.get_mem f.hx k)).1 (hx _ (List.get_mem f.hx k)).2
      (h3 _ (List.get_mem f.hx k) _ (List.get_mem f.hz i))

/-- The checks and the stabilizers of the sector commute, for a file that passes `checkInput`. -/
theorem check23_comm {f : CodeFile} {sec : Sec} (h : checkInput f sec = true) :
    ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0 :=
  comm_of_commOK (and_true' h).1 sec

/-! ### The tables -/

theorem getD_toArray (R : List (List ℕ)) (c : ℕ) :
    R.toArray.getD c [] = [] ∨ ∃ hc : c < R.length, R.toArray.getD c [] = R.get ⟨c, hc⟩ := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  by_cases hc : c < R.length
  · right
    refine ⟨hc, ?_⟩
    rw [List.getElem?_eq_getElem hc]
    rfl
  · left
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem tab_rows (f : CodeFile) (sec : Sec) : (mkTab f sec).rows = (hRows f sec).toArray := rfl

theorem tab_n (f : CodeFile) (sec : Sec) : (mkTab f sec).n = f.n := rfl

theorem good_of {f : CodeFile} {sec : Sec} (h : commOK f = true) {U : Fin f.n → ZMod 2}
    (hU : U ∈ kerOf (rowsC f sec)) : Good (mkTab f sec) ((supp U).map Fin.valEmbedding) := by
  have hrows := hRows_ok h sec
  have hP : ∀ q : Fin f.n, U q ≠ 0 ↔
      decide (q.val ∈ (supp U).map Fin.valEmbedding) = true := by
    intro q
    rw [decide_eq_true_iff, ← mem_supp]
    exact (Finset.mem_map' Fin.valEmbedding).symm
  constructor
  · intro c q hq
    rw [tab_rows] at hq
    rcases getD_toArray (hRows f sec) c with h0 | ⟨hc, h1⟩
    · rw [h0] at hq; exact absurd hq List.not_mem_nil
    · rw [h1] at hq
      exact (hrows _ (List.get_mem _ _)).2 q hq
  · intro c
    unfold RowEven
    rw [tab_rows]
    rcases getD_toArray (hRows f sec) c with h0 | ⟨hc, h1⟩
    · rw [h0]; rfl
    · rw [h1]
      have hr := hrows _ (List.get_mem (hRows f sec) ⟨c, hc⟩)
      exact (parityOn_row hr.1 hr.2 U _ hP).1 (hU ⟨c, hc⟩)

theorem goodCols_of {f : CodeFile} {sec : Sec} (h : colsOK (mkTab f sec) = true) :
    GoodCols (mkTab f sec) := by
  unfold colsOK at h
  obtain ⟨h1, h2⟩ := and_true' h
  refine ⟨?_, ?_, rfl⟩
  · intro c q hq
    by_cases hc : c < (mkTab f sec).m
    · have := List.all_eq_true.1 h1 c (List.mem_range.2 hc)
      exact List.contains_iff_mem.1 (List.all_eq_true.1 this q hq)
    · have : (mkTab f sec).rows.getD c [] = [] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none]
        · rfl
        · show (mkTab f sec).rows.size ≤ c
          have : (mkTab f sec).m = (mkTab f sec).rows.size := rfl
          omega
      rw [this] at hq
      exact absurd hq List.not_mem_nil
  · intro q
    by_cases hq : q < (mkTab f sec).cols.size
    · have := (Array.all_eq_true.1 h2) q hq
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq]
      exact of_decide_eq_true this
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      exact Nat.zero_le _

/-! ### The leaf rule -/

theorem smask_mem {f : CodeFile} {sec : Sec} (i : ℕ) :
    vecOf f.n ((mkTab f sec).smask.getD i 0) ∈ rowSpace (rowsS f sec) := by
  show vecOf f.n (((sRows f sec).toArray.map maskOf).getD i 0) ∈ _
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray]
  by_cases hi : i < (sRows f sec).length
  · rw [List.getElem?_eq_getElem hi]
    show vecOf f.n (maskOf (sRows f sec)[i]) ∈ _
    rw [vecOf_maskOf]
    exact Submodule.subset_span (s := Set.range fun k => indicator (rowsS f sec k)) ⟨⟨i, hi⟩, rfl⟩
  · rw [List.getElem?_eq_none (by omega)]
    show vecOf f.n 0 ∈ _
    rw [vecOf_zero]
    exact Submodule.zero_mem _

theorem xorL_mem {f : CodeFile} {sec : Sec} : ∀ L : List ℕ,
    vecOf f.n (xorL (mkTab f sec).smask L) ∈ rowSpace (rowsS f sec)
  | [] => by
    show vecOf f.n 0 ∈ _
    rw [vecOf_zero]
    exact Submodule.zero_mem _
  | i :: L => by
    show vecOf f.n ((mkTab f sec).smask.getD i 0 ^^^ xorL (mkTab f sec).smask L) ∈ _
    rw [vecOf_xor]
    exact Submodule.add_mem _ (smask_mem i) (xorL_mem L)

/-- **Leaf rule.**  At a leaf that `leafOK` accepts, the IN set is a nonzero stabilizer inside the
support of the least-weight logical `U`: impossible. -/
theorem leaf_sound {f : CodeFile} {sec : Sec} (h : commOK f = true)
    {hc : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0}
    {U : Fin f.n → ZMod 2} (hmin : (Sector.ofChecks (rowsC f sec) (rowsS f sec) hc).IsMinLogical U)
    (st : ByteArray) (w : ℕ) (hI : Inv ((supp U).map Fin.valEmbedding) (mkTab f sec).n st w)
    (hl : leafOK (mkTab f sec) st w = true) : False := by
  unfold leafOK at hl
  obtain ⟨h12, h3⟩ := and_true' hl
  obtain ⟨h1, h2⟩ := and_true' h12
  have hn : (mkTab f sec).n = f.n := rfl
  rw [hn] at h3
  set x := inMask f.n st with hx
  have h3' : xorL (mkTab f sec).smask (certOf (mkTab f sec) x) = x := beq_iff_eq.1 h3
  set v := vecOf f.n x with hv
  have hvq : ∀ q : Fin f.n, v q ≠ 0 ↔ rd st q.val = 1 := by
    intro q
    show (if x.testBit q.val = true then (1 : ZMod 2) else 0) ≠ 0 ↔ _
    rw [hx]
    by_cases hb : (inMask f.n st).testBit q.val = true
    · rw [if_pos hb]
      exact ⟨fun _ => ((testBit_inMask f.n st q.val).1 hb).2, fun _ => one_ne_zero⟩
    · rw [if_neg hb]
      exact ⟨fun h' => absurd rfl h', fun h' => absurd ((testBit_inMask f.n st q.val).2
        ⟨q.isLt, h'⟩) hb⟩
  -- zero syndrome
  have hvK : v ∈ kerOf (rowsC f sec) := by
    intro i
    have hr := hRows_ok h sec _ (List.get_mem (hRows f sec) i)
    refine (parityOn_row hr.1 hr.2 v (inB st) ?_).2 ?_
    · intro q
      rw [hvq]
      simp [inB]
    · have hmem : (hRows f sec).get i ∈ (mkTab f sec).rows := by
        rw [tab_rows]
        exact List.mem_toArray.2 (List.get_mem _ _)
      have := (Array.all_eq_true'.1 h2) _ hmem
      have hp : (scan st ((hRows f sec).get i)).par = false := by simpa using this
      have hn1 : ¬ ((hRows f sec).get i).countP (inB st) % 2 = 1 := by
        rw [← scan_par, hp]
        exact Bool.false_ne_true
      omega
  -- a stabilizer
  have hvS : v ∈ rowSpace (rowsS f sec) := by
    rw [hv, ← h3']
    exact xorL_mem _
  -- inside the support of `U`
  have hsub : supp v ⊆ supp U := by
    intro q hq
    have h1q := (hvq q).1 (mem_supp.1 hq)
    have := hI.cons.1 q.val h1q
    exact (Finset.mem_map' Fin.valEmbedding).1 this
  -- nonzero
  have hv0 : v ≠ 0 := by
    have hw : 0 < w := of_decide_eq_true h1
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (lt_of_lt_of_le hw hI.wle)
    have hq1 := mem_INs.1 hq
    have hqn : q < f.n := by
      by_contra hqn
      rw [rd_of_ge (by rw [hI.size]; omega)] at hq1
      exact absurd hq1 (by decide)
    intro h0
    have := (hvq ⟨q, hqn⟩).2 hq1
    rw [h0] at this
    exact this rfl
  rcases Sector.IsMinLogical.eq_zero_or_eq_of_supp_subset hmin hvK hsub with h0 | hU
  · exact hv0 h0
  · rw [hU] at hvS
    exact hmin.1.2 hvS

end QEDVerify.Check23
