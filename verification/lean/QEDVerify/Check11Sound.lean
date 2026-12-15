/-
Soundness of the verified checker `check11` (code11, code12, code13; valid for every input that
passes `checkInput11`).

## What is proved

`check11_sound`: let `f` be a parsed input file, `W` a cutoff and `sec` a sector.  If

* `checkInput11 f = true`, and
* `checkJob11 f W sec j = true` for every job `j < numJobs11 f W sec`,

then the sector `sec` of the CSS code of `f` has no nontrivial logical operator of weight `≤ W`:

  `∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) _).IsLogical v → W < wt v`.

Same shape and same notions (`checks`, `stabs`, `Sector.ofChecks`, `IsLogical`, `wt`) as
`check08_sound` and `check08v2_sound`.  No property of the code is a hypothesis.

## The argument

Take a logical operator `x` of least weight, and suppose `wt x ≤ W`.

* If its slice words occupy a single slice `u` whose single-slice words are searched by the
  cover (`covAt u`): its word `w` in `u` is a kernel word of the slice map of weight `≤ W`, and
  the same for the representative `r` of `u` (same tables, `chkRep`).  By `cover_step` some
  top-level combination of the plan of `r` avoids every row met by `w`.  With the translation
  symmetry (`symOK`), the least combination of its orbit avoids every row met by a translate
  `x'` of `x` (`exists_normal_comb`, `xorsel_iterR`, `avoid_shift`), which is again a logical of
  least weight.  The job of that combination runs `exhaust` on its domain, which reaches the
  word (`exhaust_compl`), and `leafW` tests it in slice `u`: the span test says it is a sum of
  stabilizer rows — a contradiction.
* Otherwise the search of generation 2 applies, unchanged: `mixed_complete` for active sets with
  two neighbouring slices, `pure_complete` for the other single slices, after the translation
  of the root slice (`exists_normal`).

## What is trusted

The Lean kernel, the definitions of `Basic.lean`, the three standard axioms, and the Lean
compiler and runtime that evaluate `checkInput11` and `checkJob11` natively.
-/
import QEDVerify.Check11Rot
import QEDVerify.Check08v2Sound

namespace QEDVerify.Check11

open QEDVerify QEDVerify.Check08 QEDVerify.Check08v2
open QEDVerify.Check08.Bridge (bz bz_xor bz_inj)

/-! ### The parts of the input test -/

theorem checkInput11_parts {f : CodeFile} (h : checkInput11 f = true) :
    checkCtx11 f .Z (mkCtx11 f .Z) = true ∧ checkCtx11 f .X (mkCtx11 f .X) = true ∧
      commOK f = true := by
  unfold checkInput11 at h
  obtain ⟨h1, h2⟩ := Bridge.and_true' h
  obtain ⟨h3, h4⟩ := Bridge.and_true' h1
  exact ⟨h3, h4, h2⟩

theorem checkCtx11_parts {f : CodeFile} {sec : Sec} {c : Ctx11} (h : checkCtx11 f sec c = true) :
    checkCtx2 f sec c.c2 = true ∧ chkRm c = true ∧ chkRep c = true := by
  unfold checkCtx11 at h
  obtain ⟨h1, h2⟩ := Bridge.and_true' h
  obtain ⟨h3, h4⟩ := Bridge.and_true' h1
  exact ⟨h3, h4, h2⟩

/-- The checks and the stabilizers of either sector commute, for a file that passes
`checkInput11`. -/
theorem check11_comm {f : CodeFile} (h : checkInput11 f = true) (sec : Sec) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 :=
  comm_of_commOK (checkInput11_parts h).2.2 sec

theorem dictOK_mkCtx11 (f : CodeFile) (sec : Sec) : DictOK (mkCtx11 f sec).c2 := by
  intro v hv e he
  show ((((Array.range (mkBase f sec).NS).map fun v =>
      (Array.range ((mkBase f sec).tab v).E).map fun e =>
        Thunk.mk fun _ => buildDict ((mkBase f sec).tab v) e).getD v #[]).getD e
          (Thunk.pure ∅)).get = buildDict ((mkBase f sec).tab v) e
  have hv' : v < (mkBase f sec).NS := hv
  have he' : e < ((mkBase f sec).tab v).E := he
  rw [getD_map_range _ _ _ hv', getD_map_range _ _ _ he']
  rfl

/-! ### Facts about the tables of the cover -/

theorem colw_fact {c : Ctx} (h : chkCols c = true) {v e l : ℕ} (hv : v < c.NS)
    (he : e < (c.tab v).E) (hl : l < (c.tab v).nQ) :
    (bitSet ((c.tab v).c l e)).card ≤ (c.tab v).cwAt e := by
  have h0 := (popc_col h hv he hl).1
  unfold chkCols at h
  have h1 := Bridge.allR_iff.1 (Bridge.allR_iff.1 (Bridge.allR_iff.1 h v hv) e he) l hl
  obtain ⟨h3, -⟩ := Bridge.and_true' h1
  obtain ⟨h4, -⟩ := Bridge.and_true' h3
  obtain ⟨h5, -⟩ := Bridge.and_true' h4
  obtain ⟨-, hB⟩ := Bridge.and_true' h5
  rw [← h0]
  exact of_decide_eq_true hB

theorem covTab_of {f : CodeFile} {sec : Sec} {c : Ctx11} (hc : checkCtx11 f sec c = true)
    {r : ℕ} (hr : r < c.c2.base.NS) : CovTab c r := by
  obtain ⟨hc2, hrm, -⟩ := checkCtx11_parts hc
  obtain ⟨hcb, -, -, -, -⟩ := checkCtx2_parts hc2
  have hcols := (Tabs.of_check hcb).cols
  refine ⟨?_, fun l hl e he => Bridge.cols_fact hcols hr he hl, fun l hl e he => colw_fact hcols hr he hl⟩
  intro e he b hb
  unfold chkRm at hrm
  have h1 := Bridge.allR_iff.1 (Bridge.allR_iff.1 (Bridge.allR_iff.1 hrm r hr) e he) b hb
  obtain ⟨h2, h3⟩ := Bridge.and_true' h1
  exact ⟨beq_iff_eq.1 h2, fun l hl => beq_iff_eq.1 (Bridge.allR_iff.1 h3 l hl)⟩

theorem sameTab_parts {t t' : SliceTab} (h : sameTab t t' = true) :
    t.nQ = t'.nQ ∧ t.E = t'.E ∧ t.col = t'.col := by
  unfold sameTab at h
  obtain ⟨h1, -⟩ := Bridge.and_true' h
  obtain ⟨h2, h3⟩ := Bridge.and_true' h1
  obtain ⟨h4, h5⟩ := Bridge.and_true' h2
  exact ⟨beq_iff_eq.1 h4, beq_iff_eq.1 h5, beq_iff_eq.1 h3⟩

theorem S_sameTab {t t' : SliceTab} (h : sameTab t t' = true) (w e b : ℕ) :
    S t w e b = S t' w e b := by
  obtain ⟨h1, -, h3⟩ := sameTab_parts h
  unfold S SliceTab.c
  rw [h1, h3]

theorem chkRep_spec {c : Ctx11} (h : chkRep c = true) {u : ℕ} (hu : u < c.c2.base.NS)
    (hcov : c.covAt u = true) :
    c.repAt u < c.c2.base.NS ∧ c.covAt (c.repAt u) = true ∧ c.repAt (c.repAt u) = c.repAt u ∧
      sameTab (c.tab u) (c.tab (c.repAt u)) = true := by
  unfold chkRep at h
  have h1 := Bridge.allR_iff.1 h u hu
  rw [hcov, Bool.not_true, Bool.false_or] at h1
  obtain ⟨h2, h3⟩ := Bridge.and_true' h1
  obtain ⟨h4, h5⟩ := Bridge.and_true' h2
  obtain ⟨h6, h7⟩ := Bridge.and_true' h4
  exact ⟨of_decide_eq_true h6, h7, beq_iff_eq.1 h5, h3⟩

/-! ### The jobs -/

theorem jobs_of_checkJob11 {f : CodeFile} {W : ℕ} {sec : Sec}
    (hjobs : ∀ j, j < numJobs11 f W sec → checkJob11 f W sec j = true) :
    ∀ job ∈ jobsOf11 (mkCtx11 f sec) W, (runJob11 (mkCtx11 f sec) W job {}).bad = 0 := by
  intro job hjob
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hjob
  have hlt : j < (jobsOf11 (mkCtx11 f sec) W).length := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hj
    exact h
  have hsz : numJobs11 f W sec = (jobsOf11 (mkCtx11 f sec) W).length := by
    unfold numJobs11 jobsArr11
    simp
  have h1 := hjobs j (by rw [hsz]; exact hlt)
  unfold checkJob11 jobStats11 jobsArr11 at h1
  simp only [List.getElem?_toArray, hj] at h1
  exact beq_iff_eq.1 h1

theorem mem_coverJobs {c : Ctx11} {W r gi cc : ℕ}
    (hgi : gi < max 1 (topPlan c W r).groups.length)
    (hcc : cc < 2 ^ ((topPlan c W r).groups.getD gi []).length) :
    Job11.cover r gi (cc / coverChunk * coverChunk)
      (min (2 ^ ((topPlan c W r).groups.getD gi []).length) ((cc / coverChunk + 1) * coverChunk))
      ∈ coverJobs c W r := by
  unfold coverJobs
  simp only
  rw [List.mem_flatMap]
  refine ⟨gi, List.mem_range.2 hgi, ?_⟩
  rw [List.mem_map]
  refine ⟨cc / coverChunk, List.mem_range.2 ?_, rfl⟩
  have hch : 0 < coverChunk := by decide
  apply Nat.div_lt_of_lt_mul
  generalize 2 ^ ((topPlan c W r).groups.getD gi []).length = T at hcc ⊢
  have h1 := Nat.div_add_mod (T + coverChunk - 1) coverChunk
  have h2 := Nat.mod_lt (T + coverChunk - 1) hch
  omega

theorem cover_in_jobs {c : Ctx11} {W r : ℕ} (hr : r < c.c2.base.NS) (hcov : c.covAt r = true)
    (hrep : c.repAt r = r) {job : Job11} (hjob : job ∈ coverJobs c W r) :
    job ∈ jobsOf11 c W := by
  unfold jobsOf11 pureJobs11
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_range.2 hr, ?_⟩
  rw [hcov, ite_eq_left rfl, hrep]
  simpa using hjob

/-- Reaching one combination of a cover job. -/
theorem runCover_reach {c : Ctx11} {W v gi lo hi : ℕ} {G : Prop} (cc : ℕ) (hlo : lo ≤ cc)
    (hhi : cc < hi) (hcc : cc ≠ 0)
    (hnorm : ((topSym c v (topPlan c W v)).isSome &&
        symOK c v (topPlan c W v) ((topSym c v (topPlan c W v)).getD default)) = true →
      isNormal ((topSym c v (topPlan c W v)).getD default) cc = true)
    (h : ∀ a, (exhaust c W v coverFuel
        (domSel c.rm v (topPlan c W v).e ((c.tab v).rowsAt (topPlan c W v).e).size
          (xorsel ((topPlan c W v).groups.getD gi []) cc) ((1 <<< (c.tab v).nQ) - 1))
        (cntTop a)).bad = 0 → G)
    (hb : (runCover c W v gi lo hi {}).bad = 0) : G := by
  unfold runCover at hb
  simp only at hb
  split at hb
  · simp [Stats2.fail] at hb
  · refine loopN_compl _ (fun a : Stats2 => a.bad = 0 → G) ?_ cc ?_ (hi - lo) lo {} hlo
      (by omega) hb
    · intro cc' a' h' hb'
      apply h'
      split at hb'
      · exact hb'
      · split at hb'
        · exact hb'
        · have h1 := exhaust_mono c W v coverFuel
            (domSel c.rm v (topPlan c W v).e ((c.tab v).rowsAt (topPlan c W v).e).size
              (xorsel ((topPlan c W v).groups.getD gi []) cc') ((1 <<< (c.tab v).nQ) - 1))
            (cntTop a')
          have h2 : (cntTop a').bad = a'.bad := rfl
          omega
    · intro a' hb'
      have hcc' : (cc == 0) = false := by
        cases h0 : (cc == 0)
        · rfl
        · exact absurd (beq_iff_eq.1 h0) hcc
      rw [hcc'] at hb'
      simp only [Bool.false_eq_true, ↓reduceIte] at hb'
      by_cases hs : ((topSym c v (topPlan c W v)).isSome &&
          symOK c v (topPlan c W v) ((topSym c v (topPlan c W v)).getD default)) = true
      · rw [hs, hnorm hs] at hb'
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hb'
        exact h a' hb'
      · have hs' : ((topSym c v (topPlan c W v)).isSome &&
            symOK c v (topPlan c W v) ((topSym c v (topPlan c W v)).getD default)) = false := by
          cases h0 : ((topSym c v (topPlan c W v)).isSome &&
            symOK c v (topPlan c W v) ((topSym c v (topPlan c W v)).getD default))
          · rfl
          · exact absurd h0 hs
        rw [hs'] at hb'
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hb'
        exact h a' hb'

/-- The plan of a cover slice passes `planOK`: its first job checks it. -/
theorem planOK_of_jobs {c : Ctx11} {W r : ℕ}
    (hj : ∀ job ∈ coverJobs c W r, (runJob11 c W job {}).bad = 0) :
    planOK (c.tab r) W (topPlan c W r) = true := by
  have hmem := mem_coverJobs (c := c) (W := W) (r := r) (gi := 0) (cc := 0)
    (by omega) (Nat.pow_pos (by norm_num))
  have h1 := hj _ hmem
  simp only [runJob11] at h1
  unfold runCover at h1
  simp only at h1
  cases h : planOK (c.tab r) W (topPlan c W r) with
  | true => rfl
  | false =>
    rw [h] at h1
    simp [Stats2.fail] at h1

/-! ### Symmetry facts -/

theorem symOK_parts {c : Ctx11} {v : ℕ} {p : Plan} {sy : Sym} (h : symOK c v p sy = true) :
    c.c2.base.shift = true ∧ p.groups.length = 1 ∧
      SymFacts (p.groups.headD []) ((c.tab v).rowsAt p.e).size sy ∧
      chkRotCol (c.tab v) c.c2.base.M p.e = true := by
  unfold symOK at h
  simp only at h
  obtain ⟨h1, h7⟩ := Bridge.and_true' h
  obtain ⟨h2, h6⟩ := Bridge.and_true' h1
  obtain ⟨h3, h5⟩ := Bridge.and_true' h2
  obtain ⟨h4, hlen⟩ := Bridge.and_true' h3
  obtain ⟨hsh, hgl⟩ := Bridge.and_true' h4
  refine ⟨hsh, beq_iff_eq.1 hgl, ⟨beq_iff_eq.1 hlen, of_decide_eq_true h5, ?_, ?_, ?_⟩, h7⟩
  · intro i hi
    obtain ⟨h8, -⟩ := Bridge.and_true' (Bridge.allR_iff.1 h6 i hi)
    obtain ⟨h9, -⟩ := Bridge.and_true' h8
    exact lt_of_shiftRight_zero (beq_iff_eq.1 h9)
  · intro i hi
    obtain ⟨h8, -⟩ := Bridge.and_true' (Bridge.allR_iff.1 h6 i hi)
    obtain ⟨-, h9⟩ := Bridge.and_true' h8
    exact beq_iff_eq.1 h9
  · intro i hi
    obtain ⟨-, h8⟩ := Bridge.and_true' (Bridge.allR_iff.1 h6 i hi)
    exact beq_iff_eq.1 h8

/-! ### Translations of a logical of least weight -/

theorem exists_shift_iter {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (hs : c.shift = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (x : Fin f.n → ZMod 2)
    (hx : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x) :
    0 < c.M ∧ (∀ k v, v < c.NS → ∀ l, l < (c.tab v).nQ → Wlog.shK c.M k l < (c.tab v).nQ) ∧
    ∀ k, ∃ y : Fin f.n → ZMod 2,
      (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical y ∧
      ∀ v, v < c.NS → ∀ l, l < (c.tab v).nQ →
        xAt y ((c.tab v).q (Wlog.shK c.M k l)) = xAt x ((c.tab v).q l) := by
  obtain ⟨hn, hbij, _, _, hc9⟩ := Wlog.checkCtx_parts hc
  have hsh : shiftOK f.n (hRows f sec) (sRows f sec) c = true := by
    rw [hs] at hc9
    simpa using hc9
  obtain ⟨hM, hnM, hH, hS, hq⟩ := Wlog.shiftOK_spec hsh
  obtain ⟨_, hbij2⟩ := Wlog.chkBij_spec hbij
  have hr1 : ∀ i, ∃ j, checks f sec j = (checks f sec i).map (Wlog.tau hM hnM).toEmbedding :=
    Wlog.rows_into hM hnM (hRows f sec) hH
  have hr2 : ∀ i, ∃ j, stabs f sec j = (stabs f sec i).map (Wlog.tau hM hnM).toEmbedding :=
    Wlog.rows_into hM hnM (sRows f sec) hS
  have haut : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsAut (Wlog.tau hM hnM) :=
    Code08.isAut_ofChecks _ _ comm (Wlog.tau hM hnM)
      (Code08.rowsOnto_of_into _ _ hr1) (Code08.rowsOnto_of_into _ _ hr2)
  have hlt : ∀ k v, v < c.NS → ∀ l, l < (c.tab v).nQ → Wlog.shK c.M k l < (c.tab v).nQ := by
    intro k
    induction k with
    | zero =>
      intro v _ l hl
      rw [Wlog.shK_of_mod (Nat.zero_mod _)]
      exact hl
    | succ k ih =>
      intro v hv l hl
      rw [← Wlog.shK_shK hM 1 k l]
      exact (hq v hv _ (ih v hv l hl)).1
  refine ⟨hM, hlt, ?_⟩
  intro k
  induction k with
  | zero =>
    refine ⟨x, hx, fun v _ l _ => ?_⟩
    rw [Wlog.shK_of_mod (Nat.zero_mod _)]
  | succ k ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    refine ⟨permute (Wlog.tau hM hnM) y, Wlog.isMin_permute haut hy, fun v hv l hl => ?_⟩
    have hl' := hlt k v hv l hl
    have hg : (c.tab v).q (Wlog.shK c.M k l) < f.n := by
      rw [← hn]
      exact (hbij2 v hv _ hl').1
    have e1 : (c.tab v).q (Wlog.shK c.M 1 (Wlog.shK c.M k l)) =
        Wlog.shK c.M 1 ((c.tab v).q (Wlog.shK c.M k l)) := (hq v hv _ hl').2
    rw [← Wlog.shK_shK hM 1 k l, ← hyx v hv l hl, e1, Wlog.xAt_of_lt hg,
      Wlog.xAt_of_lt (Wlog.shK_lt hM hnM 1 hg)]
    exact permute_apply (Wlog.tau hM hnM) y ⟨(c.tab v).q (Wlog.shK c.M k l), hg⟩

/-! ### The single-slice words of a cover slice -/

theorem activeOf_congr {c : Ctx} {X Y : ℕ → List ℕ} (h : ∀ v, (X v).length = (Y v).length) :
    activeOf c X = activeOf c Y := by
  unfold activeOf
  apply List.filter_congr
  intro u _
  rw [isEmpty_eq_of_length' (h u)]

/-- The mask of the word of a logical in the only slice it occupies is a light kernel word, and
its span test is the span test of the logical. -/
theorem pure_word_facts {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (x : Fin f.n → ZMod 2) (hker : x ∈ kerOf (checks f sec)) {u : ℕ}
    (hact : activeOf c (wordOf c x) = [u]) :
    u < c.NS ∧ maskOf (wordOf c x u) ≠ 0 ∧ maskOf (wordOf c x u) >>> (c.tab u).nQ = 0 ∧
      (bitSet (maskOf (wordOf c x u))).card ≤ wt x ∧
      (∀ e, e < (c.tab u).E → ∀ b, S (c.tab u) (maskOf (wordOf c x u)) e b = 0) ∧
      gmask (c.tab u) (maskOf (wordOf c x u)) = fullMask c (wordOf c x) := by
  have huA : u ∈ activeOf c (wordOf c x) := by rw [hact]; exact List.mem_cons_self
  obtain ⟨hu, hXu⟩ := Wlog.mem_activeOf.1 huA
  have hother : ∀ v, v < c.NS → v ≠ u → wordOf c x v = [] := by
    intro v hv hvu
    by_contra hne
    have h1 := Wlog.mem_activeOf.2 ⟨hv, hne⟩
    rw [hact, List.mem_singleton] at h1
    exact hvu h1
  have hnd := nodup_of_sorted (wordOf_sorted c x u)
  have hlt := wordOf_lt c x u
  have ht := Tabs.of_check hc
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    cases hw : wordOf c x u with
    | nil => exact hXu hw
    | cons q r =>
      have h1 := (Bridge.testBit_maskOf (wordOf c x u) q).2 (by rw [hw]; exact List.mem_cons_self)
      rw [h0, Nat.zero_testBit] at h1
      exact Bool.noConfusion h1
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, Nat.zero_testBit]
    cases h : (maskOf (wordOf c x u)).testBit ((c.tab u).nQ + i) with
    | false => rfl
    | true =>
      have h1 := hlt _ ((Bridge.testBit_maskOf _ _).1 h)
      omega
  · rw [card_bitSet_maskOf _ hnd, ← wordOf_weight hc x]
    exact mem_le_sum (fun v => (wordOf c x v).length) (List.range c.NS) u (List.mem_range.2 hu)
  · intro e he b
    have h1 := sigCell_bit (c.tab u) (wordOf c x u) hnd hlt e b
    obtain ⟨hn, -, -, hne', -⟩ := Bridge.pair_facts ht.pair hu he
    rw [wordOf_cells hc x hker u hu e he, hother _ hn hne', sigCell_nil, Nat.zero_testBit,
      bz_false] at h1
    exact h1.symm
  · apply Nat.eq_of_testBit_eq
    intro g
    apply Bool.eq_iff_iff.2
    unfold gmask
    rw [gmask_testBit, Bridge.testBit_fullMask, Nat.zero_testBit]
    constructor
    · rintro (h1 | ⟨l, -, h1, h2⟩)
      · exact absurd h1 Bool.false_ne_true
      · exact ⟨u, hu, l, (Bridge.testBit_maskOf _ _).1 h1, h2⟩
    · rintro ⟨v, hv, l, hl, h2⟩
      by_cases hvu : v = u
      · rw [hvu] at hl h2
        exact Or.inr ⟨l, hlt l hl, (Bridge.testBit_maskOf _ _).2 hl, h2⟩
      · rw [hother v hv hvu] at hl
        exact absurd hl List.not_mem_nil

/-- **No light logical of least weight lies in a single cover slice.** -/
theorem cover_contra {f : CodeFile} {sec : Sec} {c : Ctx11} {W : ℕ}
    (hc : checkCtx11 f sec c = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (hjobs : ∀ job ∈ jobsOf11 c W, (runJob11 c W job {}).bad = 0)
    (x : Fin f.n → ZMod 2)
    (hx : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x) (hWx : wt x ≤ W)
    {u : ℕ} (hact : activeOf c.c2.base (wordOf c.c2.base x) = [u]) (hcov : c.covAt u = true) :
    False := by
  obtain ⟨hc2, -, hrep⟩ := checkCtx11_parts hc
  obtain ⟨hcb, -, -, -, -⟩ := checkCtx2_parts hc2
  have hu : u < c.c2.base.NS := (pure_word_facts hcb x hx.1.1 hact).1
  obtain ⟨hr, hcovr, hrepr, hsame⟩ := chkRep_spec hrep hu hcov
  set r := c.repAt u with hrdef
  have hct := covTab_of hc hr
  obtain ⟨hnQ, hE, -⟩ := sameTab_parts hsame
  -- the jobs of the representative
  have hj : ∀ job ∈ coverJobs c W r, (runJob11 c W job {}).bad = 0 :=
    fun job hjob => hjobs job (cover_in_jobs hr hcovr hrepr hjob)
  have hok := planOK_of_jobs hj
  -- the end of the argument for a logical `y` of least weight occupying `u` alone, whose word
  -- avoids the rows of a combination run by some job
  have finish : ∀ (y : Fin f.n → ZMod 2),
      (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical y → wt y ≤ W →
      activeOf c.c2.base (wordOf c.c2.base y) = [u] →
      ∀ gi cc, gi < max 1 (topPlan c W r).groups.length → 1 ≤ cc →
        cc < 2 ^ ((topPlan c W r).groups.getD gi []).length →
        (((topSym c r (topPlan c W r)).isSome &&
            symOK c r (topPlan c W r) ((topSym c r (topPlan c W r)).getD default)) = true →
          isNormal ((topSym c r (topPlan c W r)).getD default) cc = true) →
        (∀ l, (maskOf (wordOf c.c2.base y u)).testBit l = true → ∀ b,
          (xorsel ((topPlan c W r).groups.getD gi []) cc).testBit b = true →
          ((c.tab r).c l (topPlan c W r).e).testBit b = false) → False := by
    intro y hy hWy hacty gi cc hgi hcc1 hcc2 hnorm havoid
    obtain ⟨-, hw0, hwlt, hwW, hker, hgm⟩ := pure_word_facts hcb y hy.1.1 hacty
    have hwlt' : maskOf (wordOf c.c2.base y u) >>> (c.tab r).nQ = 0 := by
      have : (c.tab r).nQ = (c.c2.base.tab u).nQ := hnQ.symm
      rw [this]
      exact hwlt
    have hker' : ∀ e, e < (c.tab r).E → ∀ b,
        S (c.tab r) (maskOf (wordOf c.c2.base y u)) e b = 0 := by
      intro e he b
      rw [← S_sameTab hsame]
      exact hker e (by have h0 := he; rw [← hE] at h0; exact h0) b
    -- the leaf of the word tests it in slice `u`
    have hleaf : ∀ a, (leafW c W r (maskOf (wordOf c.c2.base y u)) a).bad = 0 → False := by
      intro a ha
      unfold leafW at ha
      simp only at ha
      have hpop : ¬ W < popN (maskOf (wordOf c.c2.base y u)) := by
        have := popcChunks_le 64 (maskOf (wordOf c.c2.base y u)) 0
        unfold popN
        omega
      have hgt : popGt 64 (maskOf (wordOf c.c2.base y u)) 0 W = false := by
        cases h : popGt 64 (maskOf (wordOf c.c2.base y u)) 0 W with
        | false => rfl
        | true =>
          have := popGt_sound 64 _ 0 W h
          omega
      have hcond : (maskOf (wordOf c.c2.base y u) == 0 ||
          popGt 64 (maskOf (wordOf c.c2.base y u)) 0 W) = false := by
        simp [hw0, hgt]
      rw [hcond] at ha
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      have hucls : u ∈ c.clsOf r := by
        unfold Ctx11.clsOf
        rw [List.mem_filter, List.mem_range]
        exact ⟨hu, by simp [hcov, hrdef]⟩
      refine foldl_compl (fun st u' => pureLeaf c.c2 W u' (maskOf (wordOf c.c2.base y u)) st)
        (fun a : Stats2 => a.bad = 0 → False)
        (fun a u' h hb => h (by
          have := pureLeaf_mono c.c2 W u' (maskOf (wordOf c.c2.base y u)) a
          omega)) u (fun a' hb => ?_) (c.clsOf r) _ hucls ha
      unfold pureLeaf at hb
      have hpop' : ¬ W < popcChunks 64 (maskOf (wordOf c.c2.base y u)) 0 := hpop
      rw [ite_eq_right hw0, ite_eq_right hpop', hgm] at hb
      split at hb
      · rename_i hspan
        have hmem := inSpan_sound hcb _ hspan
        rw [vecOf_fullMask hcb y] at hmem
        exact hy.1.2 hmem
      · simp [Stats2.fail] at hb
    -- the job of the combination
    have hjob := hj _ (mem_coverJobs (c := c) (W := W) (r := r) hgi hcc2)
    simp only [runJob11] at hjob
    have hch : 0 < coverChunk := by decide
    exact runCover_reach (G := False) cc (Nat.div_mul_le_self cc coverChunk)
      (lt_min hcc2 (by
        have := Nat.lt_div_mul_add (a := cc) hch
        rw [Nat.add_mul, Nat.one_mul]
        omega)) (by omega) hnorm
      (fun a ha => exhaust_compl hct False hw0 hwlt' (le_trans hwW hWy) hker' hleaf coverFuel _ _
        (domSel_sound hct.rm (planOK_parts hok).1 hwlt'
          (fun l _ => by
            have : (1 <<< (c.tab r).nQ) - 1 = 2 ^ (c.tab r).nQ - 1 := by
              rw [Nat.one_shiftLeft]
            rw [this, Nat.testBit_two_pow_sub_one]
            simp only [decide_eq_true_eq]
            by_contra hcon
            rw [Bridge.testBit_of_shiftRight_zero hwlt' (Nat.le_of_not_lt hcon)] at *
            simp_all)
          havoid) ha) hjob
  -- the word of `x`
  obtain ⟨-, hw0, hwlt, hwW, hker, -⟩ := pure_word_facts hcb x hx.1.1 hact
  have hwlt' : maskOf (wordOf c.c2.base x u) >>> (c.tab r).nQ = 0 := by
    have : (c.tab r).nQ = (c.c2.base.tab u).nQ := hnQ.symm
    rw [this]
    exact hwlt
  obtain ⟨he, -, -, -⟩ := planOK_parts hok
  obtain ⟨g, hg, cc0, hc1, hc2, hav0⟩ := cover_step hok
    (fun l hl => hct.colw l hl (topPlan c W r).e he) hwlt' (le_trans hwW hWx)
    (fun b => by rw [← S_sameTab hsame]; exact hker _ (by have h0 := he; rw [← hE] at h0; exact h0) b)
  obtain ⟨gi, hgi, hgg⟩ := List.mem_iff_getElem.1 hg
  have hgD : (topPlan c W r).groups.getD gi [] = g := by
    rw [List.getD_eq_getElem _ _ hgi, hgg]
  by_cases hsym : ((topSym c r (topPlan c W r)).isSome &&
      symOK c r (topPlan c W r) ((topSym c r (topPlan c W r)).getD default)) = true
  · -- with the symmetry: the least combination of the orbit, and a translate of `x`
    obtain ⟨-, hsok⟩ := Bridge.and_true' hsym
    obtain ⟨hshift, hlen1, hfacts, hrot⟩ := symOK_parts hsok
    set sy := (topSym c r (topPlan c W r)).getD default with hsy
    have hg0 : (topPlan c W r).groups.headD [] = g := by
      have hgi0 : gi = 0 := by omega
      rw [← hgD, hgi0]
      cases hgr : (topPlan c W r).groups with
      | nil => rw [hgr] at hlen1; simp at hlen1
      | cons a l => rfl
    rw [hg0] at hfacts
    rw [← hgD] at hc2
    obtain ⟨j0, -, hnormal, hj1, hj2⟩ := exists_normal_comb hfacts (by omega)
      (by rw [hgD] at hc2; exact hc2)
    obtain ⟨hM, hltM, hiter⟩ := exists_shift_iter hcb hshift comm x hx
    obtain ⟨y, hy, hyx⟩ := hiter (sy.k * j0)
    have hws := Wlog.wordOf_shift hM x y (sy.k * j0) u (fun j l hl => hltM j u hu l hl)
      (hyx u hu)
    have hlenall : ∀ v, (wordOf c.c2.base y v).length = (wordOf c.c2.base x v).length := by
      intro v
      by_cases hv : v < c.c2.base.NS
      · exact (Wlog.wordOf_shift hM x y (sy.k * j0) v (fun j l hl => hltM j v hv l hl)
          (hyx v hv)).2.2
      · unfold wordOf
        simp only [Wlog.tab_nQ_of_le (Nat.le_of_not_lt hv), List.range_zero, List.filter_nil]
    have hacty : activeOf c.c2.base (wordOf c.c2.base y) = [u] := by
      rw [activeOf_congr hlenall]
      exact hact
    have hWy : wt y ≤ W := le_trans (hy.2 x hx.1) hWx
    refine finish y hy hWy hacty gi (iterR sy j0 cc0) (by omega) hj1 (by rw [hgD]; exact hj2)
      (fun _ => hnormal) ?_
    -- the translated word avoids the rotated combination
    intro l' hl' b hb
    cases hcol : ((c.tab r).c l' (topPlan c W r).e).testBit b with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨l, hl, hll⟩ := hws.2.1 l' ((Bridge.testBit_maskOf _ _).1 hl')
      have hlq : l < (c.tab r).nQ := by
        have := wordOf_lt c.c2.base x u l hl
        rw [← hnQ]
        exact this
      rw [hgD, xorsel_iterR hfacts] at hb
      rw [← hll] at hcol
      obtain ⟨b0, hb0, hcol0⟩ := avoid_shift hM hrot _ (sy.k * j0) l hlq b hb hcol
      have := hav0 l ((Bridge.testBit_maskOf _ _).2 hl) b0 hb0
      rw [hcol0] at this
      exact Bool.noConfusion this
  · -- without the symmetry: the combination itself
    rw [← hgD] at hc2 hav0
    exact finish x hx hWx hact gi cc0 (by omega) hc1 hc2 (fun h => absurd h hsym) hav0

/-! ### The theorem -/

/-- The statement for arbitrary tables that pass `checkCtx11` and have the dictionaries of
`buildDict`. -/
theorem sound_core11 {f : CodeFile} {sec : Sec} {c : Ctx11} {W : ℕ}
    (hc : checkCtx11 f sec c = true) (hd : DictOK c.c2) (hcomm : commOK f = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (hjobs : ∀ job ∈ jobsOf11 c W, (runJob11 c W job {}).bad = 0) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsLogical v → W < wt v := by
  intro v hv
  by_contra hW
  have hWv : wt v ≤ W := Nat.le_of_not_lt hW
  obtain ⟨hc2, -, -⟩ := checkCtx11_parts hc
  obtain ⟨hcb, hadjc, hS, hkern, hacert⟩ := checkCtx2_parts hc2
  have ht : Tabs2 c.c2 := ⟨Tabs.of_check hcb, hadjc, hkern, hacert, hd⟩
  -- a logical of least weight
  obtain ⟨x, hx⟩ := Sector.exists_isCostMin
    (C := Sector.ofChecks (checks f sec) (stabs f sec) comm) wt ⟨v, hv⟩
  have hxmin : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x := hx
  have hWx : wt x ≤ W := le_trans (hxmin.2 v hv) hWv
  -- a single cover slice: the cover jobs
  by_cases hcase : ∃ u, activeOf c.c2.base (wordOf c.c2.base x) = [u] ∧ c.covAt u = true
  · obtain ⟨u, hact, hcov⟩ := hcase
    exact cover_contra hc comm hjobs x hxmin hWx hact hcov
  -- otherwise: the search of generation 2
  have hadm := admissible_of_min hcb comm x hxmin
  have hAne : activeOf c.c2.base (wordOf c.c2.base x) ≠ [] := by
    intro h
    rw [h] at hadm
    simp [admissible] at hadm
  have hune : (rootState2 c.c2 (activeOf c.c2.base (wordOf c.c2.base x))).unf ≠ [] := by
    rw [rootState2_unf]
    intro h
    exact hAne (List.map_eq_nil_iff.1 h)
  obtain ⟨ev, hev⟩ := exists_least (fun u => (wordOf c.c2.base x u).length) _ hune
  have hevA : ev.id ∈ activeOf c.c2.base (wordOf c.c2.base x) := by
    have h1 := hev.1
    rw [rootState2_unf] at h1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
    exact hu
  have hv0 : wordOf c.c2.base x ev.id ≠ [] := (mem_activeOf.1 hevA).2
  obtain ⟨x', hx', hlen, hnorm⟩ : ∃ x' : Fin f.n → ZMod 2,
      (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x' ∧
      (∀ u, (wordOf c.c2.base x' u).length = (wordOf c.c2.base x u).length) ∧
      (c.c2.base.shift = true → ∃ q r, wordOf c.c2.base x' ev.id = q :: r ∧
        q % c.c2.base.M = 0) := by
    by_cases hsh : c.c2.base.shift = true
    · obtain ⟨x', h1, h2, h3⟩ := exists_normal hcb hsh comm x hxmin ev.id hv0
      exact ⟨x', h1, h2, fun _ => h3⟩
    · exact ⟨x, hxmin, fun _ => rfl, fun h => absurd h hsh⟩
  have hact : activeOf c.c2.base (wordOf c.c2.base x') = activeOf c.c2.base (wordOf c.c2.base x) :=
    activeOf_congr hlen
  have hwt : (fun u => (wordOf c.c2.base x' u).length) = fun u => (wordOf c.c2.base x u).length :=
    funext hlen
  have hX : Target2 c.c2 W (wordOf c.c2.base x') := by
    refine ⟨wordOf_sorted c.c2.base x', wordOf_lt c.c2.base x', wordOf_cells hcb x' hx'.1.1, ?_, ?_,
      ?_, maj_of_min hcb hS hcomm comm x' hx'⟩
    · rw [wordOf_weight hcb x']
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
  have hspan : inSpan c.c2.base (fullMask c.c2.base (wordOf c.c2.base x')) = true := by
    have hadm' := hX.adm
    unfold admissible at hadm'
    rw [Bool.or_eq_true] at hadm'
    by_cases hone : (activeOf c.c2.base (wordOf c.c2.base x')).length = 1
    · obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 hone
      have huA : u ∈ activeOf c.c2.base (wordOf c.c2.base x') := by
        rw [hu]
        exact List.mem_cons_self
      have hcovf : c.covAt u = false := by
        cases h : c.covAt u with
        | false => rfl
        | true =>
          exfalso
          apply hcase
          exact ⟨u, by rw [← hact]; exact hu, h⟩
      apply pure_complete ht hX hu
      intro j hj
      apply hjobs (Job11.pure u j)
      unfold jobsOf11 pureJobs11
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨u, List.mem_range.2 (mem_activeOf.1 huA).1, ?_⟩
      rw [hcovf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
    · have hmix : mixedSet c.c2.base (activeOf c.c2.base (wordOf c.c2.base x')) = true := by
        rcases hadm' with h | h
        · exact absurd (beq_iff_eq.1 h) hone
        · exact h
      apply mixed_complete ht hX hmix
      intro job hjob
      exact hjobs (Job11.mixed job) (List.mem_append_left _ (List.mem_map.2 ⟨job, hjob, rfl⟩))
  have hmem := inSpan_sound hcb _ hspan
  rw [vecOf_fullMask hcb x'] at hmem
  exact hx'.1.2 hmem

/-- **Soundness of the checker of code11–code13.**  If the input test and every job of sector
`sec` at cutoff `W` return `true`, the sector has no nontrivial logical operator of weight
`≤ W`. -/
theorem check11_sound (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput11 f = true)
    (hjobs : ∀ j, j < numJobs11 f W sec → checkJob11 f W sec j = true) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) (check11_comm hin sec)).IsLogical v →
      W < wt v := by
  have hc : checkCtx11 f sec (mkCtx11 f sec) = true := by
    cases sec
    · exact (checkInput11_parts hin).1
    · exact (checkInput11_parts hin).2.1
  exact sound_core11 hc (dictOK_mkCtx11 f sec) (checkInput11_parts hin).2.2
    (check11_comm hin sec) (jobs_of_checkJob11 hjobs)

/-- The same as an exclusion statement (`Sector.Excluded`). -/
theorem check11_excluded (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput11 f = true)
    (hjobs : ∀ j, j < numJobs11 f W sec → checkJob11 f W sec j = true) :
    (Sector.ofChecks (checks f sec) (stabs f sec) (check11_comm hin sec)).Excluded W :=
  check11_sound f W sec hin hjobs

end QEDVerify.Check11

/-! ## Axiom audit -/

#print axioms QEDVerify.Check11.check11_comm
#print axioms QEDVerify.Check11.check11_sound
#print axioms QEDVerify.Check11.check11_excluded
