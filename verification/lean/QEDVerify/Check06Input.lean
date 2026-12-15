/-
Soundness of `check06`, part 1: what `checkInput` establishes about the file.
-/
import QEDVerify.Check06Base

namespace QEDVerify.Check06

open Finset QEDVerify QEDVerify.Code06

/-! ### The Boolean tests, one by one -/

theorem nodup_of_nodupB : ∀ l : List ℕ, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun ha => ?_, nodup_of_nodupB l h.2⟩
    have h1 : l.contains a = true := List.contains_iff_mem.2 ha
    rw [h.1] at h1
    exact Bool.false_ne_true h1

theorem rowsWF_lt {n : ℕ} {rows : List (List ℕ)} (h : rowsWF n rows = true) :
    ∀ r ∈ rows, ∀ q ∈ r, q < n := by
  intro r hr q hq
  have h1 := List.all_eq_true.1 h r hr
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true (List.all_eq_true.1 h1.1 q hq)

theorem rowsWF_nodup {n : ℕ} {rows : List (List ℕ)} (h : rowsWF n rows = true) :
    ∀ r ∈ rows, r.Nodup := by
  intro r hr
  have h1 := List.all_eq_true.1 h r hr
  rw [Bool.and_eq_true] at h1
  exact nodup_of_nodupB r h1.2

theorem rowsClosed_spec {rows : List (List ℕ)} {g : ℕ → ℕ} (h : rowsClosed rows g = true) :
    ∀ r ∈ rows, ∃ r' ∈ rows, ∀ x, x ∈ r' ↔ x ∈ r.map g := by
  intro r hr
  obtain ⟨r', hr', hs⟩ := List.any_eq_true.1 (List.all_eq_true.1 h r hr)
  refine ⟨r', hr', fun x => ?_⟩
  rw [sameSet, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hs
  exact ⟨fun hx => List.contains_iff_mem.1 (hs.1 x hx),
    fun hx => List.contains_iff_mem.1 (hs.2 x hx)⟩

/-- What `colOK` tests. -/
theorem colOK_spec {cx : Ctx} (h : colOK cx = true) :
    (∀ q, q < cx.n → (cx.colOf q).length = 3 ∧ (cx.colOf q).Nodup ∧
      ∀ c ∈ cx.colOf q, c < cx.rows.size ∧ q ∈ cx.row c) ∧
    (∀ c, c < cx.rows.size → ∀ q ∈ cx.row c, c ∈ cx.colOf q) := by
  rw [colOK, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h
  constructor
  · intro q hq
    have h3 := h1 q (List.mem_range.2 hq)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h3
    obtain ⟨⟨hl, hn⟩, hall⟩ := h3
    refine ⟨hl, nodup_of_nodupB _ hn, fun c hc => ?_⟩
    have h4 := hall c hc
    exact ⟨h4.1, List.contains_iff_mem.1 h4.2⟩
  · intro c hc q hq
    have h3 := h2 c (List.mem_range.2 hc)
    rw [List.all_eq_true] at h3
    exact List.contains_iff_mem.1 (h3 q hq)

/-- What `squareFreeOK` tests. -/
theorem squareFreeOK_spec {cx : Ctx} (h : squareFreeOK cx = true) (q : ℕ) (hq : q < cx.n)
    (a b : ℕ) (ha : a ∈ cx.colOf q) (hb : b ∈ cx.colOf q) (hab : a ≠ b)
    (x : ℕ) (hx : x ≠ q) (hxa : x ∈ cx.row a) (hxb : x ∈ cx.row b) : False := by
  rw [squareFreeOK, List.all_eq_true] at h
  have h1 := nodup_of_nodupB _ (h q (List.mem_range.2 hq))
  rw [List.nodup_flatMap] at h1
  have : Std.Symm (Function.onFun List.Disjoint
      (fun c => (cx.row c).filter (fun x => x != q))) :=
    ⟨fun _ _ hd => List.Disjoint.symm hd⟩
  have h2 := h1.2.forall ha hb hab
  have hmem : ∀ c, x ∈ cx.row c → x ∈ (cx.row c).filter (fun x => x != q) := by
    intro c hc
    rw [List.mem_filter]
    exact ⟨hc, by simpa using hx⟩
  exact h2 (hmem a hxa) (hmem b hxb)

/-- What `commOK` tests. -/
theorem commOK_spec {cx : Ctx} (h : commOK cx = true) (i c : ℕ) (hi : i < cx.stab.size)
    (hc : c < cx.rows.size) : 2 ∣ (cx.stabRow i).countP (fun x => memRow cx c x) := by
  rw [commOK, List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [List.all_eq_true] at h1
  have h2 := h1 c (List.mem_range.2 hc)
  exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.1 h2)

/-! ### The fields of `InputOK` that need an argument -/

section Fields

variable {f : CodeFile} {sec : Sec}

theorem deg3_of
    (hnd : ∀ q, q < f.n → ((mkCtx f sec).colOf q).Nodup)
    (hlen : ∀ q, q < f.n → ((mkCtx f sec).colOf q).length = 3)
    (hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c)
    (q : Fin f.n) : (Finset.univ.filter fun i => q ∈ rowsC f sec i).card = 3 := by
  have himg : (Finset.univ.filter fun i : Fin (checks f sec).length => q ∈ rowsC f sec i).image
      Fin.val = ((mkCtx f sec).colOf q.val).toFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hiff q.val q.isLt i.val).2 ⟨i.isLt, mem_rowsC.1 hi⟩
    · intro hc
      obtain ⟨hlt, hmem⟩ := (hiff q.val q.isLt c).1 hc
      exact ⟨⟨c, hlt⟩, mem_rowsC.2 hmem, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
    List.toFinset_card_of_nodup (hnd q.val q.isLt), hlen q.val q.isLt]

theorem squareFree_of (hsq : squareFreeOK (mkCtx f sec) = true)
    (hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c) :
    SquareFree (rowsC f sec) := by
  intro i j hij q q' hqi hqj hq'i hq'j
  by_contra hne
  have hi : i.val ∈ (mkCtx f sec).colOf q.val :=
    (hiff q.val q.isLt i.val).2 ⟨i.isLt, mem_rowsC.1 hqi⟩
  have hj : j.val ∈ (mkCtx f sec).colOf q.val :=
    (hiff q.val q.isLt j.val).2 ⟨j.isLt, mem_rowsC.1 hqj⟩
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hqq : q'.val ≠ q.val := fun h => hne (Fin.ext h).symm
  exact squareFreeOK_spec hsq q.val q.isLt i.val j.val hi hj hij' q'.val hqq
    (mem_rowsC.1 hq'i) (mem_rowsC.1 hq'j)

theorem comm_of (hcomm : commOK (mkCtx f sec) = true)
    (hslt : ∀ r ∈ stabs f sec, ∀ q ∈ r, q < f.n)
    (hsnd : ∀ r ∈ stabs f sec, r.Nodup)
    (hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c)
    (i : Fin (checks f sec).length) (k : Fin (stabs f sec).length) :
    parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0 := by
  have hkmem : (mkCtx f sec).stabRow k.val ∈ stabs f sec := by
    rw [mkCtx_stabRow_fin]
    exact List.get_mem _ _
  have himg : (rowsC f sec i ∩ rowsS f sec k).image Fin.val =
      (((mkCtx f sec).stabRow k.val).filter (fun x => memRow (mkCtx f sec) i.val x)).toFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_inter, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨q, ⟨hqi, hqk⟩, rfl⟩
      refine ⟨mem_rowsS.1 hqk, ?_⟩
      exact List.contains_iff_mem.2 ((hiff q.val q.isLt i.val).2 ⟨i.isLt, mem_rowsC.1 hqi⟩)
    · rintro ⟨hck, hci⟩
      have hlt : c < f.n := hslt _ hkmem c hck
      have hci' : i.val ∈ (mkCtx f sec).colOf c := List.contains_iff_mem.1 hci
      exact ⟨⟨c, hlt⟩, ⟨mem_rowsC.2 ((hiff c hlt i.val).1 hci').2, mem_rowsS.2 hck⟩, rfl⟩
  have hcard : (rowsC f sec i ∩ rowsS f sec k).card =
      ((mkCtx f sec).stabRow k.val).countP (fun x => memRow (mkCtx f sec) i.val x) := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
      List.toFinset_card_of_nodup ((hsnd _ hkmem).filter _), List.countP_eq_length_filter]
  unfold parityOn
  rw [sum_indicator, hcard, ZMod.natCast_eq_zero_iff]
  exact commOK_spec hcomm k.val i.val (by simp) (by simp)

end Fields

/-- If `checkInput` accepts the file, the facts collected in `InputOK` hold. -/
theorem inputOK_of_checkInput (f : CodeFile) (sec : Sec) (h : checkInput f sec = true) :
    InputOK f sec := by
  simp only [checkInput, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hd⟩, hd2⟩, hC⟩, hS⟩, h2⟩, hcol⟩, hsq⟩, hcomm⟩, hsC⟩, huC⟩, hsS⟩, huS⟩ := h
  obtain ⟨hcol1, hcol2⟩ := colOK_spec hcol
  simp only [mkCtx_n, mkCtx_rows_size] at hcol1 hcol2
  have hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c :=
    fun q hq c => ⟨fun hc => (hcol1 q hq).2.2 c hc, fun hc => hcol2 c hc.1 q hc.2⟩
  have hnd : ∀ q, q < f.n → ((mkCtx f sec).colOf q).Nodup := fun q hq => (hcol1 q hq).2.1
  have hlen : ∀ q, q < f.n → ((mkCtx f sec).colOf q).length = 3 := fun q hq => (hcol1 q hq).1
  exact
    { m_pos := hm
      m_dvd := Nat.dvd_of_mod_eq_zero hd
      m_dvd_half := Nat.dvd_of_mod_eq_zero hd2
      row_lt := rowsWF_lt hC
      row_nodup := rowsWF_nodup hC
      row_two := fun r hr => of_decide_eq_true (List.all_eq_true.1 h2 r hr)
      stab_lt := rowsWF_lt hS
      stab_nodup := rowsWF_nodup hS
      col_nodup := hnd
      col_len := hlen
      col_iff := hiff
      deg3 := deg3_of hnd hlen hiff
      squareFree := squareFree_of hsq hiff
      comm := comm_of hcomm (rowsWF_lt hS) (rowsWF_nodup hS) hiff
      shiftC := rowsClosed_spec hsC
      unshiftC := rowsClosed_spec huC
      shiftS := rowsClosed_spec hsS
      unshiftS := rowsClosed_spec huS }

end QEDVerify.Check06

#print axioms QEDVerify.Check06.inputOK_of_checkInput
