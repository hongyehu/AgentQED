/-
Check21: one block of a job, all three parts (`block_sound`).
-/
import QEDVerify.Check21Events

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

theorem evQ_perm_swap : ∀ (E : List (ℕ × ℕ)) (φ : ℕ × ℕ → ℕ × ℕ),
    (∀ e ∈ E, φ e = e ∨ φ e = (e.2, e.1)) → (evQ (E.map φ)).Perm (evQ E) := by
  intro E φ h
  induction E with
  | nil => exact List.Perm.refl _
  | cons e E ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show ((φ e).1 :: (φ e).2 :: evQ (E.map φ)).Perm (e.1 :: e.2 :: evQ E)
    rcases h e List.mem_cons_self with he | he
    · rw [he]; exact (ih'.cons _).cons _
    · rw [he]
      exact ((ih'.cons _).cons _).trans (List.Perm.swap _ _ _)

theorem evQ_perm_map {ev : ℕ → ℕ × ℕ} : ∀ {l1 l2 : List ℕ}, l1.Perm l2 →
    (evQ (l1.map ev)).Perm (evQ (l2.map ev)) := by
  intro l1 l2 h
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact (ih.cons _).cons _
  | swap x y l =>
    show ((ev y).1 :: (ev y).2 :: (ev x).1 :: (ev x).2 :: evQ (l.map ev)).Perm
      ((ev x).1 :: (ev x).2 :: (ev y).1 :: (ev y).2 :: evQ (l.map ev))
    have h1 : ((ev y).1 :: (ev y).2 :: (ev x).1 :: (ev x).2 :: evQ (l.map ev)) =
        [(ev y).1, (ev y).2] ++ ([(ev x).1, (ev x).2] ++ evQ (l.map ev)) := rfl
    have h2 : ((ev x).1 :: (ev x).2 :: (ev y).1 :: (ev y).2 :: evQ (l.map ev)) =
        [(ev x).1, (ev x).2] ++ ([(ev y).1, (ev y).2] ++ evQ (l.map ev)) := rfl
    rw [h1, h2, ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem xorL_perm {g : ℕ → ℕ} : ∀ {U V : List ℕ}, U.Perm V → xorL g U = xorL g V := by
  intro U V h
  induction h with
  | nil => rfl
  | cons x _ ih => show g x ^^^ _ = g x ^^^ _; rw [ih]
  | swap x y l =>
    show g y ^^^ (g x ^^^ xorL g l) = g x ^^^ (g y ^^^ xorL g l)
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_comm (g y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> rw [ha, hb] at this <;> simp_all

theorem nodup_of_nodupB' {l : List ℕ} (h : nodupB l = true) : l.Nodup := nodup_of_nodupB l h

theorem evQ_length : ∀ l : List (ℕ × ℕ), (evQ l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by
    show (evQ l).length + 1 + 1 = 2 * (l.length + 1)
    rw [evQ_length l]; ring

theorem evQ_perm_forall2 : ∀ {xs E : List (ℕ × ℕ)},
    List.Forall₂ (fun x e => x = e ∨ x = (e.2, e.1)) xs E → (evQ xs).Perm (evQ E) := by
  intro xs E h
  induction h with
  | nil => exact List.Perm.refl _
  | @cons x e xs E hxe _ ih =>
    show (x.1 :: x.2 :: evQ xs).Perm (e.1 :: e.2 :: evQ E)
    rcases hxe with hxe | hxe
    · rw [hxe]; exact (ih.cons _).cons _
    · rw [hxe]; exact ((ih.cons _).cons _).trans (List.Perm.swap _ _ _)

theorem colorOf_lt (w1 w2 t : ℕ) : colorOf w1 w2 t < 4 := by
  unfold colorOf; split_ifs <;> omega

/-- The three lists of part 2 contain one entry each of three entries with the three outside
colours. -/
theorem colLists_pick {d : ℕ} (hd4 : d < 4) {ec : Array ℕ} {i1 i2 i3 : ℕ}
    (h1 : i1 < ec.size) (h2 : i2 < ec.size) (h3 : i3 < ec.size)
    (h12 : ec.getD i1 0 ≠ ec.getD i2 0) (h13 : ec.getD i1 0 ≠ ec.getD i3 0)
    (h23 : ec.getD i2 0 ≠ ec.getD i3 0)
    (hd : ∀ v ∈ [ec.getD i1 0, ec.getD i2 0, ec.getD i3 0], v ≠ d ∧ v < 4) :
    ∃ ia ib ic, [ia, ib, ic].Perm [i1, i2, i3] ∧ ia ∈ (colLists d ec).1 ∧
      ib ∈ (colLists d ec).2.1 ∧ ic ∈ (colLists d ec).2.2 := by
  set cols := (List.range 4).filter (· != d) with hcols
  set vs := [ec.getD i1 0, ec.getD i2 0, ec.getD i3 0] with hvs
  have hv : vs.Nodup := by
    rw [hvs, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.not_mem_nil, List.nodup_nil⟩
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact h12 h
      · exact h13 (List.mem_singleton.1 h)
    · intro h; exact h23 (List.mem_singleton.1 h)
  have hcolsnd : cols.Nodup := (List.nodup_range).filter _
  have hsub : ∀ v ∈ vs, v ∈ cols := by
    intro v hv'
    obtain ⟨hne, hlt⟩ := hd v hv'
    rw [hcols, List.mem_filter]
    exact ⟨List.mem_range.2 hlt, by simpa using hne⟩
  have hlen : cols.length = 3 := by rw [hcols]; interval_cases d <;> rfl
  have hperm : vs.Perm cols := by
    apply List.perm_of_nodup_nodup_toFinset_eq hv hcolsnd
    apply Finset.eq_of_subset_of_card_le
    · intro v hv'; exact List.mem_toFinset.2 (hsub v (List.mem_toFinset.1 hv'))
    · rw [List.toFinset_card_of_nodup hv, List.toFinset_card_of_nodup hcolsnd, hlen]; rfl
  -- the entry of each colour
  set g : ℕ → ℕ := fun v => if v = ec.getD i1 0 then i1 else if v = ec.getD i2 0 then i2 else i3
    with hg
  have hg1 : g (ec.getD i1 0) = i1 := if_pos rfl
  have hg2 : g (ec.getD i2 0) = i2 := by
    show (if ec.getD i2 0 = ec.getD i1 0 then i1 else if ec.getD i2 0 = ec.getD i2 0 then i2 else i3) = i2
    rw [if_neg (Ne.symm h12), if_pos rfl]
  have hg3 : g (ec.getD i3 0) = i3 := by
    show (if ec.getD i3 0 = ec.getD i1 0 then i1 else if ec.getD i3 0 = ec.getD i2 0 then i2 else i3) = i3
    rw [if_neg (Ne.symm h13), if_neg (Ne.symm h23)]
  have hgv : vs.map g = [i1, i2, i3] := by
    rw [hvs, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hg1, hg2, hg3]
  have hgec : ∀ v ∈ vs, g v < ec.size ∧ ec.getD (g v) 0 = v := by
    intro v hv'
    rw [hvs] at hv'
    rcases List.mem_cons.1 hv' with rfl | hv'
    · rw [hg1]; exact ⟨h1, rfl⟩
    rcases List.mem_cons.1 hv' with rfl | hv'
    · rw [hg2]; exact ⟨h2, rfl⟩
    rw [List.mem_singleton] at hv'
    subst hv'
    rw [hg3]; exact ⟨h3, rfl⟩
  have hmemcol : ∀ v ∈ cols, g v ∈ (List.range ec.size).filter fun i => ec.getD i 0 == v := by
    intro v hv'
    obtain ⟨hlt, heq⟩ := hgec v (hperm.mem_iff.2 hv')
    rw [List.mem_filter]
    exact ⟨List.mem_range.2 hlt, by simpa using heq⟩
  obtain ⟨c0, c1, c2, hc⟩ : ∃ c0 c1 c2, cols = [c0, c1, c2] := by
    match cols, hlen with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have hc0 : c0 ∈ cols := by rw [hc]; simp
  have hc1 : c1 ∈ cols := by rw [hc]; simp
  have hc2 : c2 ∈ cols := by rw [hc]; simp
  have hbase : [g c0, g c1, g c2].Perm [i1, i2, i3] := by
    rw [← hgv]
    have := (hperm.symm).map g
    rw [hc] at this
    exact this
  have hdef : colLists d ec =
      if ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 1 0).length ≤
          ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 0 0).length &&
        ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 2 0).length ≤
          ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 0 0).length then
        ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 1 0,
         (List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 2 0,
         (List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 0 0)
      else if ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 2 0).length ≤
          ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 1 0).length then
        ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 0 0,
         (List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 2 0,
         (List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 1 0)
      else
        ((List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 0 0,
         (List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 1 0,
         (List.range ec.size).filter fun i => ec.getD i 0 == cols.getD 2 0) := rfl
  rw [hdef]
  have e0 : cols.getD 0 0 = c0 := by rw [hc]; rfl
  have e1 : cols.getD 1 0 = c1 := by rw [hc]; rfl
  have e2 : cols.getD 2 0 = c2 := by rw [hc]; rfl
  rw [e0, e1, e2]
  split_ifs
  · exact ⟨g c1, g c2, g c0,
      (((List.Perm.swap (g c0) (g c2) []).cons (g c1)).trans (List.Perm.swap (g c0) (g c1) [g c2])).trans hbase,
      hmemcol c1 hc1, hmemcol c2 hc2, hmemcol c0 hc0⟩
  · exact ⟨g c0, g c2, g c1, ((List.Perm.swap (g c1) (g c2) []).cons (g c0)).trans hbase,
      hmemcol c0 hc0, hmemcol c2 hc2, hmemcol c1 hc1⟩
  · exact ⟨g c0, g c1, g c2, hbase, hmemcol c0 hc0, hmemcol c1 hc1, hmemcol c2 hc2⟩

/-- The block parts of the candidates. -/
theorem cval_xs3 (k : Blk) (J : ℕ) (is : List ℕ) :
    cval k.nwB (k.xs3 J is) = cval k.nwB (k.xe.getD (is.getD 0 0) #[]) ^^^
      cval k.nwB (if J ≥ 2 then k.xe.getD (is.getD 1 0) #[] else #[]) ^^^
      cval k.nwB (if J ≥ 3 then k.xe.getD (is.getD 2 0) #[] else #[]) := by
  unfold Blk.xs3
  rw [cval_cxor, cval_cxor]

/-- **One block.**  `v` a logical operator of weight `≤ W`, its main part inside the rows of the
block `B`, its outside part the events `E` (pairs of qubits of one outside row), with the shape of
the part.  Then the block cannot have passed. -/
theorem block_sound {f : CodeFile} {sec : Sec} (hin : checkInput f sec = true) {W : ℕ}
    {pl d part : ℕ} (hd4 : d < 4) {B : List ℕ} (hBmem : B ∈ (mkCtx f W sec).blocks pl d part)
    (hbad : ((mkCtx f W sec).block part d
      (fun q => colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
        ((mkPrep f sec).rowOf.getD q 0) != d)
      ((mkCtx f W sec).events pl d).1 ((mkCtx f W sec).events pl d).2 B).bad = 0)
    {comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0}
    {v : Fin f.n → ZMod 2} (hlog : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsLogical v)
    (hwt : wt v ≤ W)
    (hmain : ∀ q : Fin f.n, v q ≠ 0 →
      colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
        ((mkPrep f sec).rowOf.getD q.val 0) = d → (mkPrep f sec).rowOf.getD q.val 0 ∈ B)
    (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 < f.n ∧ e.2 < f.n ∧
      (mkPrep f sec).rowOf.getD e.1 0 = (mkPrep f sec).rowOf.getD e.2 0 ∧
      colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
        ((mkPrep f sec).rowOf.getD e.1 0) ≠ d ∧ xAt v e.1 ≠ 0 ∧ xAt v e.2 ≠ 0)
    (hEnd : (evQ E).Nodup)
    (hEcov : ∀ q : Fin f.n, v q ≠ 0 →
      colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
        ((mkPrep f sec).rowOf.getD q.val 0) ≠ d → q.val ∈ evQ E)
    (hpart : (part = 0 ∧ E.length ≤ 1) ∨
      (part = 1 ∧ E.length = 2 ∧ ∀ e ∈ E, ∀ e' ∈ E,
        colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
          ((mkPrep f sec).rowOf.getD e.1 0) =
        colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
          ((mkPrep f sec).rowOf.getD e'.1 0)) ∨
      (part = 2 ∧ E.length = 3 ∧ (E.map fun e =>
        colorOf ((mkCtx f W sec).planeChars pl).1 ((mkCtx f W sec).planeChars pl).2
          ((mkPrep f sec).rowOf.getD e.1 0)).Nodup)) :
    False := by
  obtain ⟨hc, hscol, hprim, -, -, -⟩ := checkInput_parts hin
  obtain ⟨hP0, hPR, hrowOf, hrowQ⟩ := prim_facts hprim
  set c := mkCtx f W sec with hcdef
  set w := c.planeChars pl with hw
  set ev := (c.events pl d).1 with hev
  set ec := (c.events pl d).2 with hec
  set col : ℕ → ℕ := fun t => colorOf w.1 w.2 t with hcol
  set rowOf : ℕ → ℕ := fun q => (mkPrep f sec).rowOf.getD q 0 with hrowOfdef
  set out : ℕ → Bool := fun q => colorOf w.1 w.2 ((mkPrep f sec).rowOf.getD q 0) != d with hout
  obtain ⟨hnd, hall, hst, hrq, hrun⟩ := block_unfold hbad
  set qs := blkQs c.prep B with hqs
  set st := blkSt c.prep qs with hstdef
  set rq := blkRq c.prep qs st out with hrqdef
  set L := qs.length with hL
  have hBnd : B.Nodup := nodup_of_nodupB' hnd
  have hBlt : ∀ t ∈ B, t < (mkPrep f sec).P := fun t ht =>
    of_decide_eq_true (List.all_eq_true.1 hall t ht)
  -- the rows of the block are main rows
  have hBmain : ∀ t ∈ B, col t = d := by
    intro t ht
    have hBmem' : B ∈ cov (fun n t b => c.tab.choice n t b) ((c.mainRows pl d).length + 1)
        (c.mainRows pl d) (tOf c.W part) (budgetOf part) := by
      have hdef : c.blocks pl d part = if (part == 1 && c.W / 2 < 2) || (part == 2 && c.W / 2 < 3)
          then [] else cov (fun n t b => c.tab.choice n t b) ((c.mainRows pl d).length + 1)
            (c.mainRows pl d) (tOf c.W part) (budgetOf part) := rfl
      rw [hdef] at hBmem
      split_ifs at hBmem with hx
      · exact absurd hBmem List.not_mem_nil
      · exact hBmem
    have := cov_subset _ _ _ _ _ B hBmem' t ht
    unfold Ctx.mainRows at this
    rw [List.mem_filter] at this
    exact beq_iff_eq.1 this.2
  have hqsR : qs = B.flatMap (rowAt (hRows f sec)) := rfl
  have hRrows : c.prep.R = hRows f sec := rfl
  -- facts on events
  have hevsz : ec.size = ev.size := events_size c pl d
  have hent : ∀ i, i < ev.size → (ev.getD i (0, 0)).1 < f.n ∧ (ev.getD i (0, 0)).2 < f.n ∧
      out (ev.getD i (0, 0)).1 = true ∧ out (ev.getD i (0, 0)).2 = true ∧
      (ev.getD i (0, 0)).1 ≠ (ev.getD i (0, 0)).2 ∧
      (ev.getD i (0, 0)).1 ∉ qs ∧ (ev.getD i (0, 0)).2 ∉ qs := by
    intro i hi
    obtain ⟨t, ht, hct, -, hpair⟩ := event_entry hi
    obtain ⟨h1, h2, h3⟩ := mem_pairsOf' hpair
    have hr1 := hrowOf t ht _ h1
    have hr2 := hrowOf t ht _ h2
    have hn1 := (rowAt_rows hc sec t).2 _ h1
    have hn2 := (rowAt_rows hc sec t).2 _ h2
    have hnotqs : ∀ u, u ∈ rowAt (hRows f sec) t → u ∉ qs := by
      intro u hu hq
      rw [hqsR, List.mem_flatMap] at hq
      obtain ⟨t', ht', hut'⟩ := hq
      have := hrowOf t' (hBlt t' ht') u hut'
      rw [hrowOf t ht u hu] at this
      rw [← this] at ht'
      exact hct (hBmain t ht')
    refine ⟨hn1, hn2, ?_, ?_, h3 (rowAt_rows hc sec t).1, hnotqs _ h1, hnotqs _ h2⟩
    · show (colorOf w.1 w.2 ((mkPrep f sec).rowOf.getD _ 0) != d) = true
      rw [hr1]; simpa using hct
    · show (colorOf w.1 w.2 ((mkPrep f sec).rowOf.getD _ 0) != d) = true
      rw [hr2]; simpa using hct
  -- every event of `E` is an entry
  have hfind : ∀ e ∈ E, ∃ i, i < ev.size ∧ (ev.getD i (0, 0) = e ∨ ev.getD i (0, 0) = (e.2, e.1)) ∧
      ec.getD i 0 = col (rowOf e.1) := by
    intro e he
    obtain ⟨hne, hn1, hn2, hrr, hcd, -, -⟩ := hE e he
    obtain ⟨hlt, hmemq⟩ := hrowQ e.1 hn1
    obtain ⟨-, hmemq2⟩ := hrowQ e.2 hn2
    rw [← hrr] at hmemq2
    obtain ⟨i, hi, hor, hci⟩ := event_index (c := c) (pl := pl) (d := d) hlt hcd hmemq hmemq2 hne
    refine ⟨i, hi, ?_, hci⟩
    rcases hor with h | h
    · left; rw [h]
    · right; rw [h]
  -- the core of the block, for a list `is` of entries whose qubits are those of `E`
  have hcore : ∀ is : List ℕ, (∀ i ∈ is, i < ev.size) →
      (evQ (is.map fun i => ev.getD i (0, 0))).Perm (evQ E) →
      xorL (fun u => fold60 (c.prep.R.length / 60 + 1) (rqOf rq u >>> L))
          (evQ (is.map fun i => ev.getD i (0, 0))) = 0 ∧
      xorL (fun u => rqOf rq u >>> L) (evQ (is.map fun i => ev.getD i (0, 0))) = 0 ∧
      ∀ x : Chunks, cval (L / 60 + 1) x =
          xorL (fun u => lowBits L (rqOf rq u)) (evQ (is.map fun i => ev.getD i (0, 0))) →
        dfsS (W - (evQ (is.map fun i => ev.getD i (0, 0))).length) (L / 60 + 1)
          (fun y => inSpan (mkPrep f sec).spiv
            (globOf qs y ^^^ xorL (fun u => 1 <<< u) (evQ (is.map fun i => ev.getD i (0, 0)))))
          (mkChain (L / 60 + 1) (st.outs.map (toChunks (L / 60 + 1)))) x 0 = 0 := by
    intro is his hperm
    set U := evQ (is.map fun i => ev.getD i (0, 0)) with hU
    have hmemU : ∀ u, u ∈ U ↔ u ∈ evQ E := fun u => hperm.mem_iff
    have hUnd : U.Nodup := hperm.nodup_iff.2 hEnd
    -- the qubits of `U` are outside qubits of entries
    have hUent : ∀ u ∈ U, u < f.n ∧ out u = true ∧ u ∉ qs := by
      have : ∀ is' : List ℕ, (∀ i ∈ is', i < ev.size) →
          ∀ u ∈ evQ (is'.map fun i => ev.getD i (0, 0)), u < f.n ∧ out u = true ∧ u ∉ qs := by
        intro is'
        induction is' with
        | nil => intro _ u hu; exact absurd hu List.not_mem_nil
        | cons i is' ih =>
          intro h u hu
          have hi := h i List.mem_cons_self
          obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := hent i hi
          change u ∈ (ev.getD i (0, 0)).1 :: (ev.getD i (0, 0)).2 ::
            evQ (is'.map fun i => ev.getD i (0, 0)) at hu
          rcases List.mem_cons.1 hu with hu | hu
          · rw [hu]; exact ⟨h1, h3, h6⟩
          · rcases List.mem_cons.1 hu with hu | hu
            · rw [hu]; exact ⟨h2, h4, h7⟩
            · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) u hu
      exact this is his
    have hEsupp : ∀ u ∈ evQ E, xAt v u ≠ 0 := by
      have : ∀ E' : List (ℕ × ℕ), (∀ e ∈ E', e ∈ E) → ∀ u ∈ evQ E', xAt v u ≠ 0 := by
        intro E'
        induction E' with
        | nil => intro _ u hu; exact absurd hu List.not_mem_nil
        | cons e E' ih =>
          intro h u hu
          obtain ⟨-, -, -, -, -, h1, h2⟩ := hE e (h e List.mem_cons_self)
          change u ∈ e.1 :: e.2 :: evQ E' at hu
          rcases List.mem_cons.1 hu with hu | hu
          · rw [hu]; exact h1
          · rcases List.mem_cons.1 hu with hu | hu
            · rw [hu]; exact h2
            · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) u hu
      exact this E (fun e he => he)
    exact block_core hin hBnd hBlt hqsR hL rfl rfl hst hlog hwt hUnd
      (fun u hu => ⟨(hUent u hu).1, hEsupp u ((hmemU u).1 hu)⟩)
      (fun u hu => (hUent u hu).2.2)
      (by
        intro q hq
        by_cases hcq : col (rowOf q.val) = d
        · left
          have hB := hmain q hq hcq
          rw [hqsR, List.mem_flatMap]
          exact ⟨_, hB, (hrowQ q.val q.isLt).2⟩
        · right
          exact (hmemU q.val).2 (hEcov q hq hcq))
      (fun u hu => rq_spec hrq (hUent u hu).1 (hUent u hu).2.1)
      (c.prep.R.length / 60 + 1)
  -- the tables of the block
  set es := blkEs c.prep qs rq out ev with hesdef
  set xe := blkXe c.prep qs rq out ev with hxedef
  set er := blkEr qs rq ev with herdef
  have her : ∀ i, i < ev.size → er.getD i 0 =
      xorL (fun u => rqOf rq u >>> L) (evQ [ev.getD i (0, 0)]) := by
    intro i hi
    rw [herdef, blkEr_get hi]
    show _ = _ ^^^ (_ ^^^ 0)
    rw [Nat.xor_zero]
  have hessz : es.size = ev.size := by rw [hesdef]; unfold blkEs; simp
  have hes : ∀ i, i < ev.size → es.getD i 0 =
      xorL (fun u => fold60 (c.prep.R.length / 60 + 1) (rqOf rq u >>> L))
        (evQ [ev.getD i (0, 0)]) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, -⟩ := hent i hi
    rw [hesdef, blkEs_get hi h1 h3 h2 h4]
    show _ = _ ^^^ (_ ^^^ 0)
    rw [Nat.xor_zero]
  have hxe : ∀ i, i < ev.size → cval (L / 60 + 1) (xe.getD i #[]) =
      xorL (fun u => lowBits L (rqOf rq u)) (evQ [ev.getD i (0, 0)]) := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, -⟩ := hent i hi
    rw [hxedef, blkXe_get hi h1 h3 h2 h4]
    show _ = _ ^^^ (_ ^^^ 0)
    rw [Nat.xor_zero]
  have hxorL_app : ∀ (g : ℕ → ℕ) (l1 l2 : List (ℕ × ℕ)),
      xorL g (evQ (l1 ++ l2)) = xorL g (evQ l1) ^^^ xorL g (evQ l2) := by
    intro g l1 l2
    induction l1 with
    | nil => show xorL g (evQ l2) = 0 ^^^ _; rw [Nat.zero_xor]
    | cons e l1 ih =>
      show g e.1 ^^^ (g e.2 ^^^ xorL g (evQ (l1 ++ l2))) =
        (g e.1 ^^^ (g e.2 ^^^ xorL g (evQ l1))) ^^^ xorL g (evQ l2)
      rw [ih, Nat.xor_assoc, Nat.xor_assoc]
  -- finishing: a candidate of the coset search that passed
  have hfin : ∀ (bk : Array (List ℕ)) (is : List ℕ), (∀ i ∈ is, i < ev.size) →
      (evQ (is.map fun i => ev.getD i (0, 0))).Perm (evQ E) → 1 ≤ is.length → is.length ≤ 3 →
      ((blkOf c qs st ev ec es xe er bk).cand3 is.length is).bad = 0 → False := by
    intro bk is his hperm hl1 hl3 hc3
    obtain ⟨-, hres0, hb⟩ := hcore is his hperm
    have hres : (blkOf c qs st ev ec es xe er bk).res3 is.length is = 0 := by
      rw [← hres0]
      rcases is with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, rest⟩⟩⟩⟩
      · simp only [List.length_nil] at hl1; omega
      · show er.getD i1 0 ^^^ 0 ^^^ 0 = _
        rw [Nat.xor_zero, Nat.xor_zero, her i1 (his i1 List.mem_cons_self)]
        rfl
      · show er.getD i1 0 ^^^ er.getD i2 0 ^^^ 0 = _
        rw [Nat.xor_zero, her i1 (his i1 (by simp)), her i2 (his i2 (by simp)), ← hxorL_app]
        rfl
      · show er.getD i1 0 ^^^ er.getD i2 0 ^^^ er.getD i3 0 = _
        rw [her i1 (his i1 (by simp)), her i2 (his i2 (by simp)), her i3 (his i3 (by simp)),
          ← hxorL_app, ← hxorL_app]
        rfl
      · simp only [List.length_cons] at hl3; omega
    have hd3 := cand3_dfs hc3 hres
    apply hd3
    have hlenU : (evQ (is.map fun i => ev.getD i (0, 0))).length = 2 * is.length := by
      rw [evQ_length, List.length_map]
    have hx : cval (L / 60 + 1) ((blkOf c qs st ev ec es xe er bk).xs3 is.length is) =
        xorL (fun u => lowBits L (rqOf rq u)) (evQ (is.map fun i => ev.getD i (0, 0))) := by
      rw [show L / 60 + 1 = (blkOf c qs st ev ec es xe er bk).nwB from rfl, cval_xs3]
      rcases is with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, rest⟩⟩⟩⟩
      · simp only [List.length_nil] at hl1; omega
      · show cval (L / 60 + 1) (xe.getD i1 #[]) ^^^ cval (L / 60 + 1) #[] ^^^ cval (L / 60 + 1) #[] = _
        rw [cval_empty, Nat.xor_zero, Nat.xor_zero, hxe i1 (his i1 List.mem_cons_self)]
        rfl
      · show cval (L / 60 + 1) (xe.getD i1 #[]) ^^^ cval (L / 60 + 1) (xe.getD i2 #[]) ^^^
          cval (L / 60 + 1) #[] = _
        rw [cval_empty, Nat.xor_zero, hxe i1 (his i1 (by simp)), hxe i2 (his i2 (by simp)),
          ← hxorL_app]
        rfl
      · show cval (L / 60 + 1) (xe.getD i1 #[]) ^^^ cval (L / 60 + 1) (xe.getD i2 #[]) ^^^
          cval (L / 60 + 1) (xe.getD i3 #[]) = _
        rw [hxe i1 (his i1 (by simp)), hxe i2 (his i2 (by simp)), hxe i3 (his i3 (by simp)),
          ← hxorL_app, ← hxorL_app]
        rfl
      · simp only [List.length_cons] at hl3; omega
    have := hb _ hx
    rw [hlenU, ← evsMask_eq] at this
    exact this
  -- the signatures of the entries of a tuple XOR to zero
  have hsigeq : ∀ is : List ℕ, (∀ i ∈ is, i < ev.size) →
      xorL (fun i => es.getD i 0) is =
        xorL (fun u => fold60 (c.prep.R.length / 60 + 1) (rqOf rq u >>> L))
          (evQ (is.map fun i => ev.getD i (0, 0))) := by
    intro is his
    induction is with
    | nil => rfl
    | cons i is ih =>
      show es.getD i 0 ^^^ xorL (fun i => es.getD i 0) is = _
      rw [ih (fun j hj => his j (List.mem_cons_of_mem _ hj)), hes i (his i List.mem_cons_self),
        show (i :: is).map (fun i => ev.getD i (0, 0)) = [ev.getD i (0, 0)] ++
          is.map (fun i => ev.getD i (0, 0)) from rfl, hxorL_app]
  have hsig : ∀ is : List ℕ, (∀ i ∈ is, i < ev.size) →
      (evQ (is.map fun i => ev.getD i (0, 0))).Perm (evQ E) →
      xorL (fun i => es.getD i 0) is = 0 := by
    intro is his hperm
    rw [hsigeq is his]
    exact (hcore is his hperm).1
  have hperm1 : ∀ (is : List ℕ) (E' : List (ℕ × ℕ)), List.Forall₂ (fun i e =>
      ev.getD i (0, 0) = e ∨ ev.getD i (0, 0) = (e.2, e.1)) is E' →
      (evQ (is.map fun i => ev.getD i (0, 0))).Perm (evQ E') := by
    intro is E' h
    apply evQ_perm_forall2
    induction h with
    | nil => exact List.Forall₂.nil
    | cons hx _ ih => exact List.Forall₂.cons hx ih
  -- the three parts
  have hrun' : (runPart c part d qs st ev ec es xe er).bad = 0 := hrun
  rcases hpart with ⟨rfl, hlen⟩ | ⟨rfl, hlen, hcolE⟩ | ⟨rfl, hlen, hcolE⟩
  · -- part 0
    have hk : ((blkOf c qs st ev ec es xe er (mkBuckets es es.size (Array.replicate (HB + 1) []))).cand 0 #[] [] +
        (blkOf c qs st ev ec es xe er (mkBuckets es es.size (Array.replicate (HB + 1) []))).j1).bad = 0 := hrun'
    rw [stats_add_bad] at hk
    match E, hlen, hEnd, hEcov, hfind with
    | [], _, _, hEcov, _ =>
      have hd0 := cand_dfs (k := blkOf c qs st ev ec es xe er (mkBuckets es es.size
        (Array.replicate (HB + 1) []))) (J := 0) (x := #[]) (evs := []) (by omega)
      obtain ⟨-, -, hb⟩ := hcore [] (fun i hi => absurd hi List.not_mem_nil) (List.Perm.refl _)
      exact hd0 (hb #[] (cval_empty _))
    | [e], _, _, _, hfind =>
      obtain ⟨i, hi, hor, -⟩ := hfind e List.mem_cons_self
      have hp : (evQ ([i].map fun i => ev.getD i (0, 0))).Perm (evQ [e]) :=
        hperm1 [i] [e] (List.Forall₂.cons hor List.Forall₂.nil)
      have hs := hsig [i] (by simpa using hi) hp
      have hs0 : es.getD i 0 = 0 := by
        have : es.getD i 0 ^^^ 0 = 0 := hs
        rw [Nat.xor_zero] at this; exact this
      have hj := j1_reach (k := blkOf c qs st ev ec es xe er (mkBuckets es es.size
        (Array.replicate (HB + 1) []))) (by omega) hi hs0
      exact hfin _ [i] (by simpa using hi) hp (by simp) (by simp) hj
  · -- part 1
    match E, hlen, hEnd, hfind, hcolE with
    | [e1, e2], _, hEnd, hfind, hcolE =>
      obtain ⟨i1, hi1, hor1, hc1⟩ := hfind e1 (by simp)
      obtain ⟨i2, hi2, hor2, hc2⟩ := hfind e2 (by simp)
      have hp : (evQ ([i1, i2].map fun i => ev.getD i (0, 0))).Perm (evQ [e1, e2]) :=
        hperm1 [i1, i2] [e1, e2] (List.Forall₂.cons hor1 (List.Forall₂.cons hor2 List.Forall₂.nil))
      have hndU : (evQ ([i1, i2].map fun i => ev.getD i (0, 0))).Nodup := hp.nodup_iff.2 hEnd
      have hU4 : (evQ ([i1, i2].map fun i => ev.getD i (0, 0))) =
          [(ev.getD i1 (0, 0)).1, (ev.getD i1 (0, 0)).2, (ev.getD i2 (0, 0)).1,
            (ev.getD i2 (0, 0)).2] := rfl
      rw [hU4] at hndU
      simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hndU
      obtain ⟨⟨ha1, ha2, ha3⟩, ⟨hb2, hb3⟩, hc3'⟩ := hndU
      have hdisj : disj2 (ev.getD i1 (0, 0)) (ev.getD i2 (0, 0)) = true := by
        simp only [disj2, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨⟨ha2, ha3⟩, hb2⟩, hb3⟩
      have hdisj' : disj2 (ev.getD i2 (0, 0)) (ev.getD i1 (0, 0)) = true := by
        simp only [disj2, Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨⟨Ne.symm ha2, Ne.symm hb2⟩, Ne.symm ha3⟩, Ne.symm hb3⟩
      have hne : i1 ≠ i2 := by
        intro h; subst h; exact ha2 rfl
      have hs := hsig [i1, i2] (by simp [hi1, hi2]) hp
      have hseq : es.getD i1 0 = es.getD i2 0 := by
        have : es.getD i1 0 ^^^ (es.getD i2 0 ^^^ 0) = 0 := hs
        rw [Nat.xor_zero] at this
        exact eq_of_xor_eq_zero this
      have hceq : ec.getD i1 0 = ec.getD i2 0 := by
        rw [hc1, hc2]; exact hcolE e1 (by simp) e2 (by simp)
      have hk : (blkOf c qs st ev ec es xe er (mkBuckets es es.size
          (Array.replicate (HB + 1) []))).j2.bad = 0 := hrun'
      have hbk : ∀ i, i < ev.size → i ∈ (mkBuckets es es.size
          (Array.replicate (HB + 1) [])).getD (bkey (es.getD i 0)) [] := by
        intro i hi
        exact (mkBuckets_spec es es.size _ (by simp)).2 i (by rw [hessz]; exact hi)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hj := j2_reach hk hbk hlt hi2 hseq hceq hdisj
        exact hfin _ [i1, i2] (by simp [hi1, hi2]) hp (by simp) (by simp) hj
      · have hj := j2_reach hk hbk hlt hi1 hseq.symm hceq.symm hdisj'
        have hp' : (evQ ([i2, i1].map fun i => ev.getD i (0, 0))).Perm (evQ [e1, e2]) :=
          (evQ_perm_map (List.Perm.swap i1 i2 [])).trans hp
        exact hfin _ [i2, i1] (by simp [hi1, hi2]) hp' (by simp) (by simp) hj
  · -- part 2
    match E, hlen, hEnd, hfind, hcolE, hE with
    | [e1, e2, e3], _, hEnd, hfind, hcolE, hE =>
      obtain ⟨i1, hi1, hor1, hc1⟩ := hfind e1 (by simp)
      obtain ⟨i2, hi2, hor2, hc2⟩ := hfind e2 (by simp)
      obtain ⟨i3, hi3, hor3, hc3⟩ := hfind e3 (by simp)
      have hp : (evQ ([i1, i2, i3].map fun i => ev.getD i (0, 0))).Perm (evQ [e1, e2, e3]) :=
        hperm1 [i1, i2, i3] [e1, e2, e3] (List.Forall₂.cons hor1 (List.Forall₂.cons hor2
          (List.Forall₂.cons hor3 List.Forall₂.nil)))
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_singleton,
        not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hcolE
      obtain ⟨⟨h12, h13⟩, h23⟩ := hcolE
      have hcol' : ∀ v ∈ [ec.getD i1 0, ec.getD i2 0, ec.getD i3 0], v ≠ d ∧ v < 4 := by
        intro v hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hc1]; exact ⟨(hE e1 (by simp)).2.2.2.2.1, colorOf_lt _ _ _⟩
        · rw [hc2]; exact ⟨(hE e2 (by simp)).2.2.2.2.1, colorOf_lt _ _ _⟩
        · rw [hc3]; exact ⟨(hE e3 (by simp)).2.2.2.2.1, colorOf_lt _ _ _⟩
      obtain ⟨ia, ib, ic, hperm3, hia, hib, hic⟩ := colLists_pick hd4
        (by rw [hevsz]; exact hi1) (by rw [hevsz]; exact hi2) (by rw [hevsz]; exact hi3)
        (by rw [hc1, hc2]; exact h12) (by rw [hc1, hc3]; exact h13) (by rw [hc2, hc3]; exact h23)
        hcol'
      have hp' : (evQ ([ia, ib, ic].map fun i => ev.getD i (0, 0))).Perm (evQ [e1, e2, e3]) :=
        (evQ_perm_map hperm3).trans hp
      have hlt : ∀ i ∈ [ia, ib, ic], i < ev.size := by
        intro i hi
        have := hperm3.mem_iff.1 hi
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl
        · exact hi1
        · exact hi2
        · exact hi3
      have hs := hsig [ia, ib, ic] hlt hp'
      have hseq : es.getD ic 0 = es.getD ia 0 ^^^ es.getD ib 0 := by
        have : es.getD ia 0 ^^^ (es.getD ib 0 ^^^ (es.getD ic 0 ^^^ 0)) = 0 := hs
        rw [Nat.xor_zero, ← Nat.xor_assoc] at this
        exact (eq_of_xor_eq_zero this).symm
      have hk : ((blkOf c qs st ev ec es xe er (mkBucketsL es (colLists d ec).2.2
          (Array.replicate (HB + 1) []))).j3 (colLists d ec).1 (colLists d ec).2.1).bad = 0 := hrun'
      have hbk : ic ∈ (mkBucketsL es (colLists d ec).2.2 (Array.replicate (HB + 1) [])).getD
          (bkey (es.getD ic 0)) [] :=
        (mkBucketsL_spec es _ _ (by simp)).2 ic hic
      have hj := j3_reach hk hia hib hbk hseq
      exact hfin _ [ia, ib, ic] hlt hp' (by simp) (by simp) hj

end QEDVerify.Check21
