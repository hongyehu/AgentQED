/-
Check21: what a job's tables contain (events, reduced rows, signatures, block parts).
-/
import QEDVerify.Check21Join

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

theorem getD_ofFn' {α : Type} {n : ℕ} (f : Fin n → α) (k : ℕ) (d : α) :
    (Array.ofFn f).getD k d = if h : k < n then f ⟨k, h⟩ else d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : k < n
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; rfl

theorem getD_map' {α β : Type} (f : α → β) (a : Array α) (i : ℕ) (d : α) (d' : β)
    (h : i < a.size) : (a.map f).getD i d' = f (a.getD i d) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem h]
  rfl

/-! ### Pairs of a row -/

theorem mem_pairsOf : ∀ {l : List ℕ} {a b : ℕ}, (a, b) ∈ pairsOf l → a ∈ l ∧ b ∈ l ∧ (l.Nodup → a ≠ b)
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, a, b, h => by
    rw [show pairsOf (x :: xs) = xs.map (fun y => (x, y)) ++ pairsOf xs from rfl,
      List.mem_append] at h
    rcases h with h | h
    · obtain ⟨y, hy, hxy⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy, fun hnd h' => ?_⟩
      exact (List.nodup_cons.1 hnd).1 (h' ▸ hy)
    · obtain ⟨h1, h2, h3⟩ := mem_pairsOf h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2,
        fun hnd => h3 (List.nodup_cons.1 hnd).2⟩

theorem mem_pairsOf' {l : List ℕ} {e : ℕ × ℕ} (h : e ∈ pairsOf l) :
    e.1 ∈ l ∧ e.2 ∈ l ∧ (l.Nodup → e.1 ≠ e.2) := by
  obtain ⟨a, b⟩ := e
  exact mem_pairsOf h

theorem pairsOf_complete : ∀ {l : List ℕ} {u w : ℕ}, u ∈ l → w ∈ l → u ≠ w →
    (u, w) ∈ pairsOf l ∨ (w, u) ∈ pairsOf l
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | x :: xs, u, w, hu, hw, hne => by
    rw [show pairsOf (x :: xs) = xs.map (fun y => (x, y)) ++ pairsOf xs from rfl]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact absurd rfl hne
      · exact Or.inl (List.mem_append_left _ (List.mem_map.2 ⟨w, hw', rfl⟩))
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact Or.inr (List.mem_append_left _ (List.mem_map.2 ⟨u, hu', rfl⟩))
      · rcases pairsOf_complete hu' hw' hne with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr (List.mem_append_right _ h)

/-! ### The event arrays of a job -/

/-- The event list of a job, as built by `Ctx.events`. -/
def evList (c : Ctx) (pl d : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  ((List.range c.prep.P).filter fun t => colorOf (c.planeChars pl).1 (c.planeChars pl).2 t != d).flatMap
    fun t => (pairsOf (rowAt c.prep.R t)).map fun e => (e, colorOf (c.planeChars pl).1 (c.planeChars pl).2 t)

theorem events_eq (c : Ctx) (pl d : ℕ) :
    c.events pl d = ((evList c pl d).toArray.map Prod.fst, (evList c pl d).toArray.map Prod.snd) := rfl

theorem mem_evList {c : Ctx} {pl d : ℕ} {e : ℕ × ℕ} {col : ℕ} (h : (e, col) ∈ evList c pl d) :
    ∃ t, t < c.prep.P ∧ colorOf (c.planeChars pl).1 (c.planeChars pl).2 t ≠ d ∧
      col = colorOf (c.planeChars pl).1 (c.planeChars pl).2 t ∧ e ∈ pairsOf (rowAt c.prep.R t) := by
  unfold evList at h
  rw [List.mem_flatMap] at h
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨⟨e', hcol⟩, he', heq⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [List.mem_filter] at ht
  exact ⟨t, List.mem_range.1 ht.1, by simpa using ht.2, rfl, he'⟩

/-- Entry `i` of the arrays is a pair of an outside row, with the colour of that row. -/
theorem event_entry {c : Ctx} {pl d i : ℕ} (hi : i < (c.events pl d).1.size) :
    ∃ t, t < c.prep.P ∧ colorOf (c.planeChars pl).1 (c.planeChars pl).2 t ≠ d ∧
      (c.events pl d).2.getD i 0 = colorOf (c.planeChars pl).1 (c.planeChars pl).2 t ∧
      (c.events pl d).1.getD i (0, 0) ∈ pairsOf (rowAt c.prep.R t) := by
  rw [events_eq] at hi ⊢
  simp only [Array.size_map, List.size_toArray] at hi
  have hmem : (evList c pl d)[i] ∈ evList c pl d := List.getElem_mem hi
  have h1 : ((evList c pl d).toArray.map Prod.fst).getD i (0, 0) = ((evList c pl d)[i]).1 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    simp [hi]
  have h2 : ((evList c pl d).toArray.map Prod.snd).getD i 0 = ((evList c pl d)[i]).2 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    simp [hi]
  rw [h1, h2]
  obtain ⟨t, ht, hc, hcol, he⟩ := mem_evList (e := (evList c pl d)[i].1) (col := (evList c pl d)[i].2)
    hmem
  exact ⟨t, ht, hc, hcol, he⟩

/-- Every pair of distinct qubits of an outside row is an entry (in one of its two orders). -/
theorem event_index {c : Ctx} {pl d t u w : ℕ} (ht : t < c.prep.P)
    (hc : colorOf (c.planeChars pl).1 (c.planeChars pl).2 t ≠ d)
    (hu : u ∈ rowAt c.prep.R t) (hw : w ∈ rowAt c.prep.R t) (hne : u ≠ w) :
    ∃ i, i < (c.events pl d).1.size ∧
      ((c.events pl d).1.getD i (0, 0) = (u, w) ∨ (c.events pl d).1.getD i (0, 0) = (w, u)) ∧
      (c.events pl d).2.getD i 0 = colorOf (c.planeChars pl).1 (c.planeChars pl).2 t := by
  have hmem : ∃ e, (e = (u, w) ∨ e = (w, u)) ∧
      (e, colorOf (c.planeChars pl).1 (c.planeChars pl).2 t) ∈ evList c pl d := by
    have htr : t ∈ (List.range c.prep.P).filter
        fun t => colorOf (c.planeChars pl).1 (c.planeChars pl).2 t != d := by
      rw [List.mem_filter]; exact ⟨List.mem_range.2 ht, by simpa using hc⟩
    rcases pairsOf_complete hu hw hne with h | h
    · exact ⟨(u, w), Or.inl rfl, List.mem_flatMap.2 ⟨t, htr, List.mem_map.2 ⟨_, h, rfl⟩⟩⟩
    · exact ⟨(w, u), Or.inr rfl, List.mem_flatMap.2 ⟨t, htr, List.mem_map.2 ⟨_, h, rfl⟩⟩⟩
  obtain ⟨e, he, hm⟩ := hmem
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [events_eq]; simpa using hi
  · rw [events_eq, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    simp [hi, hget, he]
  · rw [events_eq, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    simp [hi, hget]

theorem events_size (c : Ctx) (pl d : ℕ) : (c.events pl d).2.size = (c.events pl d).1.size := by
  rw [events_eq]; simp

/-! ### The block's tables -/

theorem block_unfold {c : Ctx} {part d : ℕ} {out : ℕ → Bool} {ev : Array (ℕ × ℕ)} {ec : Array ℕ}
    {B : List ℕ} (h : (c.block part d out ev ec B).bad = 0) :
    nodupB B = true ∧ B.all (fun t => decide (t < c.prep.P)) = true ∧
      (blkSt c.prep (blkQs c.prep B)).bad = false ∧
      (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out).any Option.isNone = false ∧
      (runPart c part d (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) ev ec
        (blkEs c.prep (blkQs c.prep B) (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out) out ev)
        (blkXe c.prep (blkQs c.prep B) (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out) out ev)
        (blkEr (blkQs c.prep B) (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out) ev)).bad = 0 := by
  have hdef : c.block part d out ev ec B =
      if (!(nodupB B && B.all (fun t => decide (t < c.prep.P))) ||
          (blkSt c.prep (blkQs c.prep B)).bad) = true then ({ bad := 1 } : Stats)
      else if (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out).any
          Option.isNone = true then ({ bad := 1 } : Stats)
      else
        let s := runPart c part d (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) ev ec
          (blkEs c.prep (blkQs c.prep B) (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out) out ev)
          (blkXe c.prep (blkQs c.prep B) (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out) out ev)
          (blkEr (blkQs c.prep B) (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out) ev)
        { s with rects := s.rects + 1 } := rfl
  rw [hdef] at h
  by_cases h1 : (!(nodupB B && B.all (fun t => decide (t < c.prep.P))) ||
      (blkSt c.prep (blkQs c.prep B)).bad) = true
  · rw [if_pos h1] at h; exact absurd h (by decide)
  · rw [if_neg h1] at h
    by_cases h2 : (blkRq c.prep (blkQs c.prep B) (blkSt c.prep (blkQs c.prep B)) out).any
        Option.isNone = true
    · rw [if_pos h2] at h; exact absurd h (by decide)
    · rw [if_neg h2] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1
      have hb : (nodupB B && B.all (fun t => decide (t < c.prep.P))) = true := by
        cases hh : (nodupB B && B.all (fun t => decide (t < c.prep.P)))
        · exfalso; rw [hh] at h1; exact h1.1 rfl
        · rfl
      simp only [Bool.and_eq_true] at hb
      exact ⟨hb.1, hb.2, by simpa using h1.2, by simpa using h2, h⟩

theorem rq_spec {p : Prep} {qs : List ℕ} {st : St} {out : ℕ → Bool}
    (h : (blkRq p qs st out).any Option.isNone = false) {u : ℕ} (hu : u < p.n) (ho : out u = true) :
    fullRed2 qs.length st.piv (2 * p.R.length + 4) (p.scol.getD u 0 <<< qs.length) 0 =
      some (rqOf (blkRq p qs st out) u) := by
  have hget : (blkRq p qs st out).getD u none =
      fullRed2 qs.length st.piv (2 * p.R.length + 4) (p.scol.getD u 0 <<< qs.length) 0 := by
    unfold blkRq
    rw [getD_ofFn', dif_pos hu]
    simp [ho]
  have hsz : u < (blkRq p qs st out).size := by unfold blkRq; simpa using hu
  have hsome : ((blkRq p qs st out).getD u none).isSome = true := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz]
    simp only [Option.getD_some]
    have := Array.any_eq_false.1 h u hsz
    cases hx : (blkRq p qs st out)[u] with
    | none => rw [hx] at this; exact absurd rfl this
    | some y => rfl
  unfold rqOf
  rw [← hget]
  cases hx : (blkRq p qs st out).getD u none with
  | none => rw [hx] at hsome; exact absurd hsome (by decide)
  | some y => rfl

theorem blkEs_get {p : Prep} {qs : List ℕ} {rq : Array (Option ℕ)} {out : ℕ → Bool}
    {ev : Array (ℕ × ℕ)} {i : ℕ} (hi : i < ev.size)
    (h1 : (ev.getD i (0, 0)).1 < p.n) (h1o : out (ev.getD i (0, 0)).1 = true)
    (h2 : (ev.getD i (0, 0)).2 < p.n) (h2o : out (ev.getD i (0, 0)).2 = true) :
    (blkEs p qs rq out ev).getD i 0 =
      fold60 (p.R.length / 60 + 1) (rqOf rq (ev.getD i (0, 0)).1 >>> qs.length) ^^^
        fold60 (p.R.length / 60 + 1) (rqOf rq (ev.getD i (0, 0)).2 >>> qs.length) := by
  unfold blkEs
  simp only []
  rw [getD_map' _ _ _ (0, 0) 0 hi]
  show (Array.ofFn (n := p.n) fun q => if out q.val = true then
      fold60 (p.R.length / 60 + 1) (rqOf rq q.val >>> qs.length) else 0).getD (ev.getD i (0, 0)).1 0 ^^^
    (Array.ofFn (n := p.n) fun q => if out q.val = true then
      fold60 (p.R.length / 60 + 1) (rqOf rq q.val >>> qs.length) else 0).getD (ev.getD i (0, 0)).2 0 = _
  rw [getD_ofFn, getD_ofFn, dif_pos h1, dif_pos h2]
  show (if out (ev.getD i (0, 0)).1 = true then _ else 0) ^^^ (if out (ev.getD i (0, 0)).2 = true then _ else 0) = _
  rw [if_pos h1o, if_pos h2o]

theorem blkEr_get {qs : List ℕ} {rq : Array (Option ℕ)} {ev : Array (ℕ × ℕ)} {i : ℕ}
    (hi : i < ev.size) :
    (blkEr qs rq ev).getD i 0 =
      (rqOf rq (ev.getD i (0, 0)).1 >>> qs.length) ^^^ (rqOf rq (ev.getD i (0, 0)).2 >>> qs.length) := by
  unfold blkEr
  rw [getD_map' _ _ _ (0, 0) 0 hi]

theorem blkXe_get {p : Prep} {qs : List ℕ} {rq : Array (Option ℕ)} {out : ℕ → Bool}
    {ev : Array (ℕ × ℕ)} {i : ℕ} (hi : i < ev.size)
    (h1 : (ev.getD i (0, 0)).1 < p.n) (h1o : out (ev.getD i (0, 0)).1 = true)
    (h2 : (ev.getD i (0, 0)).2 < p.n) (h2o : out (ev.getD i (0, 0)).2 = true) :
    cval (qs.length / 60 + 1) ((blkXe p qs rq out ev).getD i #[]) =
      lowBits qs.length (rqOf rq (ev.getD i (0, 0)).1) ^^^
        lowBits qs.length (rqOf rq (ev.getD i (0, 0)).2) := by
  have hpow : (2 : ℕ) ^ qs.length ≤ 2 ^ (60 * (qs.length / 60 + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  unfold blkXe
  simp only []
  rw [getD_map' _ _ _ (0, 0) #[] hi]
  show cval (qs.length / 60 + 1) (cxor (qs.length / 60 + 1)
    ((Array.ofFn (n := p.n) fun q => if out q.val = true then
      toChunks (qs.length / 60 + 1) (lowBits qs.length (rqOf rq q.val)) else #[]).getD (ev.getD i (0, 0)).1 #[])
    ((Array.ofFn (n := p.n) fun q => if out q.val = true then
      toChunks (qs.length / 60 + 1) (lowBits qs.length (rqOf rq q.val)) else #[]).getD (ev.getD i (0, 0)).2 #[])) = _
  rw [getD_ofFn', getD_ofFn', dif_pos h1, dif_pos h2]
  show cval (qs.length / 60 + 1) (cxor (qs.length / 60 + 1)
    (if out (ev.getD i (0, 0)).1 = true then _ else #[]) (if out (ev.getD i (0, 0)).2 = true then _ else #[])) = _
  rw [if_pos h1o, if_pos h2o]
  rw [cval_cxor, cval_toChunks (Nat.lt_of_lt_of_le (lowBits_lt _ _) hpow),
    cval_toChunks (Nat.lt_of_lt_of_le (lowBits_lt _ _) hpow)]

end QEDVerify.Check21
