/-
Soundness of the verified checker `check08v2` (generation 2 of the "slices with a shared
budget" checker; written for code8, valid for every input that passes `checkInput2`).

## What is proved

`check08v2_sound`: let `f` be a parsed input file, `W` a cutoff and `sec` a sector.  If

* `checkInput2 f = true`, and
* `checkJob2 f W sec j = true` for every job `j < numJobs2 f W sec`,

then the sector `sec` of the CSS code of `f` has no nontrivial logical operator of weight `≤ W`:

  `∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) _).IsLogical v → W < wt v`.

The statement has the same shape and the same notions (`checks`, `stabs`, `Sector.ofChecks`,
`IsLogical`, `wt`) as `check08_sound` of generation 1; only the checker differs.
`checkInput2`, `numJobs2`, `checkJob2` are the functions of `Check08v2Def.lean` that the
executable `check08v2` evaluates.  No property of the code is a hypothesis.

## Rules of generation 2 and the lemma behind each

* single-slice active sets, C8-R6 (b): sums of at most `W / m` vectors of each of `m` kernel
  bases with disjoint free positions — `kcert_decomp`, `free_count_le`, `kenumB_compl`, `pure_complete`;
* affine shortcut, C8-R12 — `kcert_decomp`, `listing2_compl`;
* dictionary of words of at most three qubits, C8-R11 — `buildDict_compl`, `listing2_compl`;
* stabilizer majority, strict form, C8-R4 — `maj_of_min` (on
  `Sector.IsMinLogical.two_mul_inter_le`), `majOK_target`;
* isolated-odd bound and even-cell parity, C8-R14, C8-R13 (b) — `iso_bound`, `even_sigCell`,
  `cellLB2_le`;
* everything of generation 1 (cell decomposition, admissible active sets, translation
  normalisation of the root slice, least event and its floors, zero-target floor, listing by
  unsatisfied rows, span test) — the lemmas of `Check08Bridge`, `Check08Wlog`, `Check08Listing`,
  `Check08Search`, reused.

The target followed by the search is a logical operator of least weight, translated so that its
root slice is in normal position; the majority rule needs least weight, and translation
preserves it (`exists_normal`).

## What is trusted

As for generation 1: the Lean kernel, the definitions of `Basic.lean`, the three standard
axioms, and the Lean compiler and runtime that evaluate `checkInput2` and `checkJob2` natively.
-/
import QEDVerify.Check08v2Search
import QEDVerify.Check08Wlog

namespace QEDVerify.Check08v2

open QEDVerify QEDVerify.Check08

theorem checkInput2_parts {f : CodeFile} (h : checkInput2 f = true) :
    checkCtx2 f .Z (mkCtx2 f .Z) = true ∧ checkCtx2 f .X (mkCtx2 f .X) = true ∧
      commOK f = true := by
  unfold checkInput2 at h
  obtain ⟨h1, h2⟩ := Bridge.and_true' h
  obtain ⟨h3, h4⟩ := Bridge.and_true' h1
  exact ⟨h3, h4, h2⟩

theorem checkCtx2_parts {f : CodeFile} {sec : Sec} {c : Ctx2} (h : checkCtx2 f sec c = true) :
    checkCtx f sec c.base = true ∧ chkAdj c = true ∧ c.srows.toList = sRows f sec ∧
      chkKern c = true ∧ chkAcert c = true := by
  unfold checkCtx2 at h
  obtain ⟨h4, hE⟩ := Bridge.and_true' h
  obtain ⟨h3, hD⟩ := Bridge.and_true' h4
  obtain ⟨h2, hC⟩ := Bridge.and_true' h3
  obtain ⟨hA, hB⟩ := Bridge.and_true' h2
  exact ⟨hA, hB, beq_iff_eq.1 hC, hD, hE⟩

/-- The checks and the stabilizers of either sector commute, for a file that passes
`checkInput2`. -/
theorem check08v2_comm {f : CodeFile} (h : checkInput2 f = true) (sec : Sec) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 :=
  comm_of_commOK (checkInput2_parts h).2.2 sec

/-! ### The dictionaries of `mkCtx2` -/

theorem getD_map_range {α : Type} (g : ℕ → α) (n i : ℕ) (hi : i < n) (d : α) :
    ((Array.range n).map g).getD i d = g i := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem dictOK_mkCtx2 (f : CodeFile) (sec : Sec) : DictOK (mkCtx2 f sec) := by
  intro v hv e he
  show ((((Array.range (mkCtx f sec).NS).map fun v =>
      (Array.range ((mkCtx f sec).tab v).E).map fun e =>
        Thunk.mk fun _ => buildDict ((mkCtx f sec).tab v) e).getD v #[]).getD e
          (Thunk.pure ∅)).get = buildDict ((mkCtx f sec).tab v) e
  have hv' : v < (mkCtx f sec).NS := hv
  have he' : e < ((mkCtx f sec).tab v).E := he
  rw [getD_map_range _ _ _ hv', getD_map_range _ _ _ he']
  rfl

/-! ### Stabilizer majority for a logical of least weight -/

theorem maj_of_min {f : CodeFile} {sec : Sec} {c : Ctx2} (hc : checkCtx f sec c.base = true)
    (hS : c.srows.toList = sRows f sec) (hcomm : commOK f = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (x : Fin f.n → ZMod 2)
    (hx : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x) :
    ∀ h, 2 * ((c.srows.getD h []).countP fun g =>
        (fullMask c.base (wordOf c.base x)).testBit g) ≤ (c.srows.getD h []).length := by
  intro h
  by_cases hh : h < c.srows.size
  · have hmem : c.srows.getD h [] ∈ sRows f sec := by
      rw [← hS]
      simp [Array.getD_eq_getD_getElem?, hh]
    generalize c.srows.getD h [] = row at hmem ⊢
    -- the rows of the file have no repeated entry and stay in range
    have hrow : row.Nodup ∧ ∀ q ∈ row, q < f.n := by
      unfold commOK at hcomm
      obtain ⟨h12, -⟩ := Bridge.and_true' hcomm
      obtain ⟨h1, h2⟩ := Bridge.and_true' h12
      cases sec with
      | Z => exact Bridge.rows_ok h2 row hmem
      | X => exact Bridge.rows_ok h1 row hmem
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
    have hstab : indicator (stabs f sec k) ∈
        (Sector.ofChecks (checks f sec) (stabs f sec) comm).S :=
      Submodule.subset_span ⟨k, rfl⟩
    have h1 := hx.two_mul_inter_le hstab
    have hk' : stabs f sec k = rowSet f.n row := by
      show rowSet f.n ((sRows f sec).get k) = rowSet f.n row
      rw [hk]
    have hbit : ∀ q : Fin f.n,
        (fullMask c.base (wordOf c.base x)).testBit q.val = true ↔ x q ≠ 0 := by
      intro q
      have h2 := congrFun (vecOf_fullMask hc x) q
      have h3 : (if (fullMask c.base (wordOf c.base x)).testBit q.val = true then (1 : ZMod 2)
          else 0) = x q := h2
      constructor
      · intro hb
        rw [ite_eq_left hb] at h3
        rw [← h3]
        exact one_ne_zero
      · intro hne
        by_contra hb
        rw [ite_eq_right hb] at h3
        exact hne h3.symm
    have hinter : supp x ∩ rowSet f.n row = rowSet f.n
        (row.filter fun g => (fullMask c.base (wordOf c.base x)).testBit g) := by
      ext q
      rw [Finset.mem_inter, mem_supp, mem_rowSet, mem_rowSet, List.mem_filter, ← hbit q]
      exact ⟨fun hq => ⟨hq.2, hq.1⟩, fun hq => ⟨hq.2, hq.1⟩⟩
    rw [Code08.supp_indicator, hk', hinter,
      Bridge.card_rowSet (hrow.1.filter _) (fun q hq => hrow.2 q (List.mem_filter.1 hq).1),
      ← List.countP_eq_length_filter] at h1
    have h4 : wt (indicator (rowSet f.n row)) = row.length := by
      unfold wt
      rw [Code08.supp_indicator, Bridge.card_rowSet hrow.1 hrow.2]
    rw [h4] at h1
    exact h1
  · have h0 : c.srows.getD h [] = [] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hh)]
    rw [h0]
    simp

/-! ### The theorem -/

theorem isEmpty_eq_of_length' {l l' : List ℕ} (h : l.length = l'.length) :
    l.isEmpty = l'.isEmpty := by
  cases l <;> cases l' <;> simp at h ⊢

theorem jobs_of_checkJob2 {f : CodeFile} {W : ℕ} {sec : Sec}
    (hjobs : ∀ j, j < numJobs2 f W sec → checkJob2 f W sec j = true) :
    ∀ job ∈ jobsOf2 (mkCtx2 f sec) W, (runJob2 (mkCtx2 f sec) W job {}).bad = 0 := by
  intro job hjob
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hjob
  have hlt : j < (jobsOf2 (mkCtx2 f sec) W).length := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hj
    exact h
  have hsz : numJobs2 f W sec = (jobsOf2 (mkCtx2 f sec) W).length := by
    unfold numJobs2 jobsArr2
    simp
  have h1 := hjobs j (by rw [hsz]; exact hlt)
  unfold checkJob2 jobStats2 jobsArr2 at h1
  simp only [List.getElem?_toArray, hj] at h1
  exact beq_iff_eq.1 h1

/-- The statement for arbitrary tables that pass `checkCtx2` and have the dictionaries of
`buildDict`. -/
theorem sound_core2 {f : CodeFile} {sec : Sec} {c : Ctx2} {W : ℕ}
    (hc2 : checkCtx2 f sec c = true) (hd : DictOK c) (hcomm : commOK f = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (hjobs : ∀ job ∈ jobsOf2 c W, (runJob2 c W job {}).bad = 0) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsLogical v → W < wt v := by
  intro v hv
  by_contra hW
  have hWv : wt v ≤ W := Nat.le_of_not_lt hW
  obtain ⟨hc, hadjc, hS, hkern, hacert⟩ := checkCtx2_parts hc2
  have ht : Tabs2 c := ⟨Tabs.of_check hc, hadjc, hkern, hacert, hd⟩
  -- a logical of least weight
  obtain ⟨x, hx⟩ := Sector.exists_isCostMin
    (C := Sector.ofChecks (checks f sec) (stabs f sec) comm) wt ⟨v, hv⟩
  have hxmin : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x := hx
  have hadm := admissible_of_min hc comm x hxmin
  -- its root slice: the slice whose event is least at the root state
  have hAne : activeOf c.base (wordOf c.base x) ≠ [] := by
    intro h
    rw [h] at hadm
    simp [admissible] at hadm
  have hune : (rootState2 c (activeOf c.base (wordOf c.base x))).unf ≠ [] := by
    rw [rootState2_unf]
    intro h
    exact hAne (List.map_eq_nil_iff.1 h)
  obtain ⟨ev, hev⟩ := exists_least (fun u => (wordOf c.base x u).length) _ hune
  have hevA : ev.id ∈ activeOf c.base (wordOf c.base x) := by
    have h1 := hev.1
    rw [rootState2_unf] at h1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
    exact hu
  have hv0 : wordOf c.base x ev.id ≠ [] := (mem_activeOf.1 hevA).2
  -- translate it so that the root slice is in normal position
  obtain ⟨x', hx', hlen, hnorm⟩ : ∃ x' : Fin f.n → ZMod 2,
      (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x' ∧
      (∀ u, (wordOf c.base x' u).length = (wordOf c.base x u).length) ∧
      (c.base.shift = true → ∃ q r, wordOf c.base x' ev.id = q :: r ∧ q % c.base.M = 0) := by
    by_cases hsh : c.base.shift = true
    · obtain ⟨x', h1, h2, h3⟩ := exists_normal hc hsh comm x hxmin ev.id hv0
      exact ⟨x', h1, h2, fun _ => h3⟩
    · exact ⟨x, hxmin, fun _ => rfl, fun h => absurd h hsh⟩
  have hact : activeOf c.base (wordOf c.base x') = activeOf c.base (wordOf c.base x) := by
    unfold activeOf
    apply List.filter_congr
    intro u _
    rw [isEmpty_eq_of_length' (hlen u)]
  have hwt : (fun u => (wordOf c.base x' u).length) = fun u => (wordOf c.base x u).length :=
    funext hlen
  -- the translate has all the properties the search needs
  have hX : Target2 c W (wordOf c.base x') := by
    refine ⟨wordOf_sorted c.base x', wordOf_lt c.base x', wordOf_cells hc x' hx'.1.1, ?_, ?_, ?_,
      maj_of_min hc hS hcomm comm x' hx'⟩
    · rw [wordOf_weight hc x']
      exact le_trans (hx'.2 v hv) hWv
    · rw [hact]
      exact hadm
    · intro ev' hev' hsh
      rw [hact, hwt] at hev'
      have hid : ev'.id = ev.id := by
        have h1 := hev'.2 ev hev.1
        have h2 := hev.2 ev' hev'.1
        unfold ekey at h1 h2
        rw [Prod.Lex.toLex_le_toLex] at h1 h2
        dsimp only at h1 h2
        omega
      rw [hid]
      exact hnorm hsh
  -- the search reached it, and the span test accepted it: it is a stabilizer
  have hspan := search_complete2 ht hX hjobs
  have hmem := inSpan_sound hc _ hspan
  rw [vecOf_fullMask hc x'] at hmem
  exact hx'.1.2 hmem

/-- **Soundness of the checker of generation 2.**  If the input test and every job of sector
`sec` at cutoff `W` return `true`, the sector has no nontrivial logical operator of weight
`≤ W`. -/
theorem check08v2_sound (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput2 f = true)
    (hjobs : ∀ j, j < numJobs2 f W sec → checkJob2 f W sec j = true) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) (check08v2_comm hin sec)).IsLogical v →
      W < wt v := by
  have hc2 : checkCtx2 f sec (mkCtx2 f sec) = true := by
    cases sec
    · exact (checkInput2_parts hin).1
    · exact (checkInput2_parts hin).2.1
  exact sound_core2 hc2 (dictOK_mkCtx2 f sec) (checkInput2_parts hin).2.2
    (check08v2_comm hin sec) (jobs_of_checkJob2 hjobs)

/-- The same as an exclusion statement (`Sector.Excluded`). -/
theorem check08v2_excluded (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput2 f = true)
    (hjobs : ∀ j, j < numJobs2 f W sec → checkJob2 f W sec j = true) :
    (Sector.ofChecks (checks f sec) (stabs f sec) (check08v2_comm hin sec)).Excluded W :=
  check08v2_sound f W sec hin hjobs

end QEDVerify.Check08v2

/-! ## Axiom audit -/

#print axioms QEDVerify.Check08v2.check08v2_comm
#print axioms QEDVerify.Check08v2.check08v2_sound
#print axioms QEDVerify.Check08v2.check08v2_excluded
