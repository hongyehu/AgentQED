/-
Adapted for `check07g` (code25) from `Check07Input.lean`: namespace
`QEDVerify.Check07.G`, `checkInput` -> `checkInputG` (`Check07GDef.lean`), `check07_` -> `check07g_`;
new `odd_of_oddDegOK`; `inputOK_of_checkInputG` proves `evenSrc`.
The text below is otherwise that of `Check07Input.lean`.
-/
/-
Soundness of `check07`, part 1: what `checkInputG` establishes about the file, and what
`checkExchange` establishes about a permutation of the qubits (sector exchange).
Ported from `Check06Input.lean`; new are the column degree `deg`, the covering class
(`coverOK_spec`, `cover_of`) and `exchange_of_checkExchange`.
-/
import QEDVerify.Check07GBase

namespace QEDVerify.Check07.G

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
    (∀ q, q < cx.n → (cx.colOf q).length = cx.deg ∧ (cx.colOf q).Nodup ∧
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

/-- What `coverOK` tests. -/
theorem coverOK_spec {cx : Ctx} (h : coverOK cx = true) (q : ℕ) (hq : q < cx.n) :
    ((cx.colOf q).filter (fun c => decide (c < cx.rows.size / cx.deg))).length = 1 := by
  simp only [coverOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h q hq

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

theorem degq_of
    (hnd : ∀ q, q < f.n → ((mkCtx f sec).colOf q).Nodup)
    (hlen : ∀ q, q < f.n → ((mkCtx f sec).colOf q).length = (mkCtx f sec).deg)
    (hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c)
    (q : Fin f.n) :
    (Finset.univ.filter fun i => q ∈ rowsC f sec i).card = (mkCtx f sec).deg := by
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

/-- Every qubit lies on exactly one check of the covering class. -/
theorem cover_of (hcov : coverOK (mkCtx f sec) = true)
    (hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c)
    (q : Fin f.n) : ∃! i, i ∈ coverSet f sec ∧ q ∈ rowsC f sec i := by
  have h1 := coverOK_spec hcov q.val q.isLt
  rw [mkCtx_rows_size] at h1
  obtain ⟨c0, hc0⟩ := List.length_eq_one_iff.1 h1
  have hmem : c0 ∈ ((mkCtx f sec).colOf q.val).filter
      (fun c => decide (c < (checks f sec).length / (mkCtx f sec).deg)) := by
    rw [hc0]
    exact List.mem_singleton.2 rfl
  rw [List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨hcol, hk⟩ := hmem
  obtain ⟨hlt, hrow⟩ := (hiff q.val q.isLt c0).1 hcol
  refine ⟨⟨c0, hlt⟩, ⟨?_, mem_rowsC.2 hrow⟩, ?_⟩
  · simp only [coverSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk
  · rintro i ⟨hi, hqi⟩
    simp only [coverSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h2 : i.val ∈ ((mkCtx f sec).colOf q.val).filter
        (fun c => decide (c < (checks f sec).length / (mkCtx f sec).deg)) := by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨(hiff q.val q.isLt i.val).2 ⟨i.isLt, mem_rowsC.1 hqi⟩, hi⟩
    rw [hc0, List.mem_singleton] at h2
    exact Fin.ext h2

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

/-- What `oddDegOK` tests. -/
theorem odd_of_oddDegOK {cx : Ctx} (h : oddDegOK cx = true) : Odd cx.deg := by
  simp only [oddDegOK, beq_iff_eq] at h
  exact Nat.odd_iff.2 h

/-- If `checkInputG` accepts the file, the facts collected in `InputOK` hold. -/
theorem inputOK_of_checkInputG (f : CodeFile) (sec : Sec) (h : checkInputG f sec = true) :
    InputOK f sec := by
  simp only [checkInputG, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hd⟩, hd2⟩, hC⟩, hS⟩, h2⟩, hdeg⟩, hcol⟩, hcov⟩, hsq⟩, hcomm⟩, hsC⟩, huC⟩,
    hsS⟩, huS⟩ := h
  obtain ⟨hcol1, hcol2⟩ := colOK_spec hcol
  simp only [mkCtx_n, mkCtx_rows_size] at hcol1 hcol2
  have hiff : ∀ q, q < f.n → ∀ c,
      c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c :=
    fun q hq c => ⟨fun hc => (hcol1 q hq).2.2 c hc, fun hc => hcol2 c hc.1 q hc.2⟩
  have hnd : ∀ q, q < f.n → ((mkCtx f sec).colOf q).Nodup := fun q hq => (hcol1 q hq).2.1
  have hlen : ∀ q, q < f.n → ((mkCtx f sec).colOf q).length = (mkCtx f sec).deg :=
    fun q hq => (hcol1 q hq).1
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
      deg_ge := hdeg
      degq := degq_of hnd hlen hiff
      evenSrc := hcov.imp (fun h => cover_of h hiff) (fun h => odd_of_oddDegOK h)
      squareFree := squareFree_of hsq hiff
      comm := comm_of hcomm (rowsWF_lt hS) (rowsWF_nodup hS) hiff
      shiftC := rowsClosed_spec hsC
      unshiftC := rowsClosed_spec huC
      shiftS := rowsClosed_spec hsS
      unshiftS := rowsClosed_spec huS }

/-! ### Sector exchange -/

/-- If the members of `r'` are the images under `g` of the members of `r`, and `σ` acts as `g`
on the qubit numbers, the set of `r'` is the image of the set of `r`.  The entries of `r` have to
be qubit numbers: an entry `x ≥ N` has an image `g x` that `σ` does not account for. -/
theorem rowSet_image {N : ℕ} {g : ℕ → ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ q, (σ q).val = g q.val) {r r' : List ℕ} (hr : ∀ x ∈ r, x < N)
    (h : ∀ x, x ∈ r' ↔ x ∈ r.map g) :
    rowSet N r' = (rowSet N r).map σ.toEmbedding := by
  ext q
  rw [Finset.mem_map_equiv, mem_rowSet, mem_rowSet, h, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have e : σ ⟨x, hr x hx⟩ = q := Fin.ext (by rw [hσ]; exact hxq)
    rw [← e, Equiv.symm_apply_apply]
    exact hx
  · intro hq
    refine ⟨_, hq, ?_⟩
    rw [← hσ, Equiv.apply_symm_apply]

/-- What `rowsInto` tests. -/
theorem rowsInto_spec {A B : List (List ℕ)} {g : ℕ → ℕ} (h : rowsInto A B g = true) :
    ∀ r ∈ A, ∃ r' ∈ B, ∀ x, x ∈ r' ↔ x ∈ r.map g := by
  intro r hr
  obtain ⟨r', hr', hs⟩ := List.any_eq_true.1 (List.all_eq_true.1 h r hr)
  refine ⟨r', hr', fun x => ?_⟩
  rw [sameSet, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hs
  exact ⟨fun hx => List.contains_iff_mem.1 (hs.1 x hx),
    fun hx => List.contains_iff_mem.1 (hs.2 x hx)⟩

/-- A permutation `σ` that acts as `g` on the qubit numbers, with inverse acting as `h`, maps the
rows of `L` onto the rows of `L'` if `g` maps every row of `L` to a row of `L'` and `h` every row
of `L'` to a row of `L`. -/
theorem mapsRows_of_rowsInto {N : ℕ} {L L' : List (List ℕ)} {g h : ℕ → ℕ}
    (hL' : ∀ r ∈ L', ∀ q ∈ r, q < N) (hL : ∀ r ∈ L, ∀ q ∈ r, q < N)
    (h1 : rowsInto L L' g = true) (h2 : rowsInto L' L h = true)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ q, (σ q).val = g q.val)
    (hσ' : ∀ q, (σ.symm q).val = h q.val) :
    MapsRows σ (rowsOf N L) (rowsOf N L') := by
  constructor
  · intro k
    obtain ⟨r', hr', hs⟩ := rowsInto_spec h1 _ (List.get_mem L k)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr'
    refine ⟨i, ?_⟩
    show rowSet N (L'.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hi]
    exact rowSet_image hσ (hL _ (List.get_mem L k)) hs
  · intro i
    obtain ⟨r', hr', hs⟩ := rowsInto_spec h2 _ (List.get_mem L' i)
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hr'
    refine ⟨k, ?_⟩
    show rowSet N (L'.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hk, rowSet_image hσ' (hL' _ (List.get_mem L' i)) hs]
    exact (map_symm_map σ.symm _).symm

/-- **Sector exchange from a test on the file.**  If `checkExchange` accepts the list `pi`, the
map `x ↦ pi[x]` is a permutation of the qubits that carries the rows of `hx` onto the rows of
`hz` and the rows of `hz` onto the rows of `hx`.

The hypotheses `hx`, `hz` (the entries of the rows are qubit numbers) are needed: `checkExchange`
does not test them, and `rowsOf` forgets an entry `x ≥ f.n` while `checkExchange` maps it to
`pi.getD x 0 = 0`.  (For `n = 2`, `pi = [0, 1]`, `hx = [[1, 5], [0, 1]]`, `hz = [[0, 1]]` the test
accepts, but the row sets are `{1}, {0, 1}` and `{0, 1}`.)  Both are fields of `InputOK` for either
sector (`row_lt`, `stab_lt`). -/
theorem exchange_of_checkExchange (f : CodeFile) (pi : List ℕ) (h : checkExchange f pi = true)
    (hx : ∀ r ∈ f.hx, ∀ q ∈ r, q < f.n) (hz : ∀ r ∈ f.hz, ∀ q ∈ r, q < f.n) :
    ∃ π : Equiv.Perm (Fin f.n),
      Code06.MapsRows π (rowsOf f.n f.hx) (rowsOf f.n f.hz) ∧
      Code06.MapsRows π (rowsOf f.n f.hz) (rowsOf f.n f.hx) := by
  simp only [checkExchange, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hlt⟩, -⟩, hlen'⟩, hlt'⟩, hinv⟩, hxzg⟩, hzxg⟩, hxzh⟩, hzxh⟩ := h
  rw [List.all_eq_true] at hlt hlt' hinv
  have hg : ∀ x, x < f.n → pi.getD x 0 < f.n := by
    intro x hx'
    have hx'' : x < pi.length := by rw [hlen]; exact hx'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx'', Option.getD_some]
    exact of_decide_eq_true (hlt _ (List.getElem_mem hx''))
  have hh : ∀ y, y < f.n → (invList f.n pi).getD y 0 < f.n := by
    intro y hy
    have hy' : y < (invList f.n pi).length := by rw [hlen']; exact hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy', Option.getD_some]
    exact of_decide_eq_true (hlt' _ (List.getElem_mem hy'))
  have hhg : ∀ x, x < f.n → (invList f.n pi).getD (pi.getD x 0) 0 = x := by
    intro x hx'
    have h1 := hinv x (List.mem_range.2 hx')
    rw [Bool.and_eq_true] at h1
    exact beq_iff_eq.1 h1.1
  have hgh : ∀ y, y < f.n → pi.getD ((invList f.n pi).getD y 0) 0 = y := by
    intro y hy
    have h1 := hinv y (List.mem_range.2 hy)
    rw [Bool.and_eq_true] at h1
    exact beq_iff_eq.1 h1.2
  let π : Equiv.Perm (Fin f.n) :=
    { toFun := fun q => ⟨pi.getD q.val 0, hg q.val q.isLt⟩
      invFun := fun q => ⟨(invList f.n pi).getD q.val 0, hh q.val q.isLt⟩
      left_inv := fun q => Fin.ext (hhg q.val q.isLt)
      right_inv := fun q => Fin.ext (hgh q.val q.isLt) }
  have hπ : ∀ q, (π q).val = pi.getD q.val 0 := fun _ => rfl
  have hπ' : ∀ q, (π.symm q).val = (invList f.n pi).getD q.val 0 := fun _ => rfl
  exact ⟨π, mapsRows_of_rowsInto hz hx hxzg hzxh hπ hπ',
    mapsRows_of_rowsInto hx hz hzxg hxzh hπ hπ'⟩

end QEDVerify.Check07.G

#print axioms QEDVerify.Check07.G.inputOK_of_checkInputG
#print axioms QEDVerify.Check07.G.exchange_of_checkExchange
