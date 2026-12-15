/-
Check21: the loops over events reach every tuple of events with zero signature.
-/
import QEDVerify.Check21BlockCore

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

theorem cand_dfs {k : Blk} {J : ℕ} {x : Chunks} {evs : List (ℕ × ℕ)}
    (h : (k.cand J x evs).bad = 0) :
    dfsS (k.W - 2 * J) k.nwB (fun y => inSpan k.spiv (globOf k.qs y ^^^ evsMask evs)) k.ch x 0 ≠ 0 := by
  intro h0
  have hdef : k.cand J x evs = match dfsS (k.W - 2 * J) k.nwB
      (fun y => inSpan k.spiv (globOf k.qs y ^^^ evsMask evs)) k.ch x 0 with
    | 0 => { bad := 1, edges := 1 }
    | r + 1 => { edges := 1, qnodes := r + 1 } := rfl
  rw [hdef, h0] at h
  exact absurd h (by decide)

/-- The three block parts of a candidate given by event indices. -/
def Blk.xs3 (c : Blk) (J : ℕ) (is : List ℕ) : Chunks :=
  cxor c.nwB (cxor c.nwB (c.xe.getD (is.getD 0 0) #[])
    (if J ≥ 2 then c.xe.getD (is.getD 1 0) #[] else #[]))
    (if J ≥ 3 then c.xe.getD (is.getD 2 0) #[] else #[])

theorem cand3_dfs {k : Blk} {J : ℕ} {is : List ℕ} (h : (k.cand3 J is).bad = 0)
    (hres : k.res3 J is = 0) :
    dfsS (k.W - 2 * J) k.nwB
      (fun y => inSpan k.spiv (globOf k.qs y ^^^ evsMask (is.map fun i => k.ev.getD i (0, 0))))
      k.ch (k.xs3 J is) 0 ≠ 0 := by
  have hdef : k.cand3 J is =
      if k.W - 2 * J < cwt3 (k.xe.getD (is.getD 0 0) #[])
          (if J ≥ 2 then k.xe.getD (is.getD 1 0) #[] else #[])
          (if J ≥ 3 then k.xe.getD (is.getD 2 0) #[] else #[]) (topU k.ch) k.nwB then {}
      else if k.res3 J is != 0 then {}
      else k.cand J (k.xs3 J is) (is.map fun i => k.ev.getD i (0, 0)) := rfl
  rw [hdef] at h
  by_cases hp : k.W - 2 * J < cwt3 (k.xe.getD (is.getD 0 0) #[])
      (if J ≥ 2 then k.xe.getD (is.getD 1 0) #[] else #[])
      (if J ≥ 3 then k.xe.getD (is.getD 2 0) #[] else #[]) (topU k.ch) k.nwB
  · apply dfsS_root
    show k.W - 2 * J < cwtAndNot (cxor k.nwB (cxor k.nwB (k.xe.getD (is.getD 0 0) #[])
      (if J ≥ 2 then k.xe.getD (is.getD 1 0) #[] else #[]))
      (if J ≥ 3 then k.xe.getD (is.getD 2 0) #[] else #[])) (topU k.ch) k.nwB
    rw [← cwt3_eq _ _ _ _ k.nwB k.nwB le_rfl]
    exact hp
  · rw [if_neg hp, hres] at h
    exact cand_dfs h

/-- The qubits of a list of events. -/
def evQ : List (ℕ × ℕ) → List ℕ
  | [] => []
  | e :: es => e.1 :: e.2 :: evQ es

theorem evsMask_eq : ∀ evs : List (ℕ × ℕ),
    evsMask evs = xorL (fun u => 1 <<< u) (evQ evs) := by
  intro evs
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    show (1 <<< e.1) ^^^ (1 <<< e.2) ^^^ evsMask evs = (1 <<< e.1) ^^^ ((1 <<< e.2) ^^^ _)
    rw [ih, Nat.xor_assoc]

theorem cval_empty' (nw : ℕ) : cval nw #[] = 0 := cval_empty nw

/-! ### The loops -/

theorem j1_reach {k : Blk} (h : k.j1.bad = 0) {i : ℕ} (hi : i < k.ev.size)
    (hs : k.es.getD i 0 = 0) : (k.cand3 1 [i]).bad = 0 := by
  have := (sumUp_bad _ _ _ h).2 i hi
  simp only [hs, beq_self_eq_true, if_true] at this
  exact this

theorem j2_reach {k : Blk} (h : k.j2.bad = 0)
    (hbk : ∀ i, i < k.ev.size → i ∈ k.bk.getD (bkey (k.es.getD i 0)) [])
    {i1 i2 : ℕ} (h12 : i1 < i2) (hi2 : i2 < k.ev.size)
    (hs : k.es.getD i1 0 = k.es.getD i2 0) (hc : k.ec.getD i1 0 = k.ec.getD i2 0)
    (hd : disj2 (k.ev.getD i1 (0, 0)) (k.ev.getD i2 (0, 0)) = true) :
    (k.cand3 2 [i1, i2]).bad = 0 := by
  have h1 := (sumUp_bad _ _ _ h).2 i2 hi2
  simp only [] at h1
  have h2 := (sumList_bad _ _ _ h1).2 i1 (by rw [← hs]; exact hbk i1 (by omega))
  simp only [decide_eq_true h12, hs, hc, hd, beq_self_eq_true, Bool.and_self, Bool.true_and,
    if_true] at h2
  exact h2

theorem j3in_reach {k : Blk} {s1 i1 : ℕ} : ∀ (l : List ℕ) (acc : Stats),
    (k.j3in s1 i1 l acc).bad = 0 → ∀ i2 ∈ l, ∀ i3 ∈ k.bk.getD (bkey (s1 ^^^ k.es.getD i2 0)) [],
      k.es.getD i3 0 = s1 ^^^ k.es.getD i2 0 → (k.cand3 3 [i1, i2, i3]).bad = 0 := by
  intro l
  induction l with
  | nil => intro acc _ i2 hi2; exact absurd hi2 List.not_mem_nil
  | cons j rest ih =>
    intro acc h i2 hi2 i3 hi3 hs
    have hdef : k.j3in s1 i1 (j :: rest) acc = k.j3in s1 i1 rest
        (match k.bk.getD (bkey (s1 ^^^ k.es.getD j 0)) [] with
          | [] => acc
          | l => sumList (fun i3 => if k.es.getD i3 0 == s1 ^^^ k.es.getD j 0 then
              k.cand3 3 [i1, j, i3] else {}) l acc) := rfl
    rw [hdef] at h
    rcases List.mem_cons.1 hi2 with hij | hrest
    · subst hij
      -- the bucket of `j` is not empty
      have hacc := (j3in_bad_acc rest _ h)
      revert hacc
      cases hb : k.bk.getD (bkey (s1 ^^^ k.es.getD i2 0)) [] with
      | nil => rw [hb] at hi3; exact absurd hi3 List.not_mem_nil
      | cons a l =>
        intro hacc
        rw [hb] at hi3
        have := (sumList_bad _ _ _ hacc).2 i3 hi3
        simp only [hs, beq_self_eq_true, if_true] at this
        exact this
    · exact ih _ h i2 hrest i3 hi3 hs
where
  j3in_bad_acc : ∀ (l : List ℕ) (acc : Stats), (k.j3in s1 i1 l acc).bad = 0 → acc.bad = 0 := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons j rest ih =>
      intro acc h
      have hdef : k.j3in s1 i1 (j :: rest) acc = k.j3in s1 i1 rest
          (match k.bk.getD (bkey (s1 ^^^ k.es.getD j 0)) [] with
            | [] => acc
            | l => sumList (fun i3 => if k.es.getD i3 0 == s1 ^^^ k.es.getD j 0 then
                k.cand3 3 [i1, j, i3] else {}) l acc) := rfl
      rw [hdef] at h
      have h1 := ih _ h
      revert h1
      cases k.bk.getD (bkey (s1 ^^^ k.es.getD j 0)) [] with
      | nil => exact id
      | cons a l => intro h1; exact (sumList_bad _ _ _ h1).1

theorem j3_reach {k : Blk} {la lb : List ℕ} (h : (k.j3 la lb).bad = 0) {i1 i2 i3 : ℕ}
    (h1 : i1 ∈ la) (h2 : i2 ∈ lb) (h3 : i3 ∈ k.bk.getD (bkey (k.es.getD i3 0)) [])
    (hs : k.es.getD i3 0 = k.es.getD i1 0 ^^^ k.es.getD i2 0) :
    (k.cand3 3 [i1, i2, i3]).bad = 0 := by
  have ha := (sumList_bad _ _ _ h).2 i1 h1
  rw [hs] at h3
  exact j3in_reach lb _ ha i2 h2 i3 h3 hs

theorem mkBucketsL_spec (es : Array ℕ) : ∀ (l : List ℕ) (bk : Array (List ℕ)), bk.size = HB + 1 →
    (∀ b x, x ∈ bk.getD b [] → x ∈ (mkBucketsL es l bk).getD b []) ∧
    ∀ i ∈ l, i ∈ (mkBucketsL es l bk).getD (bkey (es.getD i 0)) [] := by
  intro l
  induction l with
  | nil => intro bk _; exact ⟨fun b x hx => hx, fun i hi => absurd hi List.not_mem_nil⟩
  | cons j l ih =>
    intro bk hsz
    have hdef : mkBucketsL es (j :: l) bk = mkBucketsL es l
        (bk.setIfInBounds (bkey (es.getD j 0)) (j :: bk.getD (bkey (es.getD j 0)) [])) := rfl
    rw [hdef]
    have hsz' : (bk.setIfInBounds (bkey (es.getD j 0)) (j :: bk.getD (bkey (es.getD j 0)) [])).size
        = HB + 1 := by rw [Array.size_setIfInBounds, hsz]
    obtain ⟨hmono, hmem⟩ := ih _ hsz'
    have hlt : bkey (es.getD j 0) < bk.size := by rw [hsz]; exact bkey_lt _
    refine ⟨fun b x hx => hmono b x ?_, fun i hi => ?_⟩
    · rw [getD_set_list]
      by_cases hb : bkey (es.getD j 0) = b
      · rw [if_pos ⟨hb, hlt⟩]
        rw [← hb] at hx
        exact List.mem_cons_of_mem _ hx
      · rw [if_neg (fun h => hb h.1)]; exact hx
    · rcases List.mem_cons.1 hi with hi | hi
      · subst hi
        apply hmono
        rw [getD_set_list, if_pos ⟨rfl, hlt⟩]
        exact List.mem_cons_self
      · exact hmem i hi

end QEDVerify.Check21
