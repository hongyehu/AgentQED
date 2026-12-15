/-
Verified checker for the "slices with a shared budget" search: the two choices "without loss of
generality" that the search makes about the operator it looks for.

* `admissible_of_min` — a minimum-weight logical occupies a single slice or two neighbouring
  slices, so its active set is one of those in the job list (C8-R5, C8-R6 (a)).
* `exists_normal` — if the tables say that the cyclic shift is a symmetry (`Ctx.shift`), a
  minimum-weight logical can be translated so that a given non-empty slice has its least
  position at `t = 0`, without changing any slice weight (C8-R2, C8-R7).

Both use only what `checkCtx` has verified about the tables.
-/
import QEDVerify.Check08Spec

namespace QEDVerify.Check08

open QEDVerify

namespace Wlog

/-! ### Reading the checks -/

theorem allR_iff {n : ℕ} {p : ℕ → Bool} : allR n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allR
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    exact h i (List.mem_range.2 hi)
  · intro h i hi
    exact h i (List.mem_range.1 hi)

theorem checkCtx_parts {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true) :
    c.n = f.n ∧ chkBij c = true ∧ chkCover (hRows f sec) c = true ∧
      chkRows (hRows f sec) c = true ∧
      (!c.shift || shiftOK f.n (hRows f sec) (sRows f sec) c) = true := by
  unfold checkCtx at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩, _⟩, _⟩, _⟩, h9⟩ := hc
  exact ⟨h1, h2, h4, h5, h9⟩

theorem chkBij_spec {c : Ctx} (h : chkBij c = true) :
    (∀ g, g < c.n → c.slAt g < c.NS ∧ c.locAt g < (c.tab (c.slAt g)).nQ ∧
      (c.tab (c.slAt g)).q (c.locAt g) = g) ∧
    (∀ v, v < c.NS → ∀ l, l < (c.tab v).nQ → (c.tab v).q l < c.n ∧
      c.slAt ((c.tab v).q l) = v ∧ c.locAt ((c.tab v).q l) = l) := by
  unfold chkBij at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  constructor
  · intro g hg
    have h1 := allR_iff.1 ha g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  · intro v hv l hl
    have h1 := allR_iff.1 (allR_iff.1 hb v hv) l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem chkCover_spec {H : List (List ℕ)} {c : Ctx} (h : chkCover H c = true) (i : ℕ)
    (hi : i < H.length) :
    ∃ v e b, v < c.NS ∧ e < (c.tab v).E ∧ b < ((c.tab v).rowsAt e).size ∧
      (c.tab v).rowAt e b = i := by
  unfold chkCover at h
  have h1 := allR_iff.1 h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨_, _, _, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

/-- Every qubit of a row listed in cell `e` of slice `v` lies in one of the two slices of the
cell. -/
theorem chkRows_slice {H : List (List ℕ)} {c : Ctx} (h : chkRows H c = true) {v e b : ℕ}
    (hv : v < c.NS) (he : e < (c.tab v).E) (hb : b < ((c.tab v).rowsAt e).size) {g : ℕ}
    (hg : g ∈ H.getD ((c.tab v).rowAt e b) []) :
    c.slAt g = v ∨ c.slAt g = (c.tab v).neiAt e := by
  unfold chkRows at h
  have h1 := allR_iff.1 (allR_iff.1 (allR_iff.1 h v hv) e he) b hb
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have h2 := h1.1 g hg
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  exact h2.1.2

theorem shiftOK_spec {n : ℕ} {H S : List (List ℕ)} {c : Ctx} (h : shiftOK n H S c = true) :
    0 < c.M ∧ n % c.M = 0 ∧
      (∀ r ∈ H, ∃ r' ∈ H, sameSet (r.map (shG c.M)) r' = true) ∧
      (∀ r ∈ S, ∃ r' ∈ S, sameSet (r.map (shG c.M)) r' = true) ∧
      (∀ v, v < c.NS → ∀ l, l < (c.tab v).nQ → shG c.M l < (c.tab v).nQ ∧
        (c.tab v).q (shG c.M l) = shG c.M ((c.tab v).q l)) := by
  unfold shiftOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨of_decide_eq_true h1, beq_iff_eq.1 h2, ?_, ?_, ?_⟩
  · intro r hr
    exact List.any_eq_true.1 (List.all_eq_true.1 h3 r hr)
  · intro r hr
    exact List.any_eq_true.1 (List.all_eq_true.1 h4 r hr)
  · intro v hv l hl
    have h6 := allR_iff.1 (allR_iff.1 h5 v hv) l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h6
    exact h6

theorem sameSet_iff {a b : List ℕ} (h : sameSet a b = true) (q : ℕ) : q ∈ a ↔ q ∈ b := by
  unfold sameSet at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  exact ⟨fun hq => List.contains_iff_mem.1 (h.1 q hq), fun hq => List.contains_iff_mem.1 (h.2 q hq)⟩

/-- A slice number beyond the table has no qubits. -/
theorem tab_nQ_of_le {c : Ctx} {v : ℕ} (h : c.NS ≤ v) : (c.tab v).nQ = 0 := by
  have h' : c.sl.size ≤ v := h
  unfold Ctx.tab
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h']
  rfl

/-! ### Slice words -/

theorem mem_wordOf {c : Ctx} {n : ℕ} {x : Fin n → ZMod 2} {v l : ℕ} :
    l ∈ wordOf c x v ↔ l < (c.tab v).nQ ∧ xAt x ((c.tab v).q l) ≠ 0 := by
  unfold wordOf
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem xAt_of_lt {n : ℕ} {x : Fin n → ZMod 2} {g : ℕ} (h : g < n) : xAt x g = x ⟨g, h⟩ := by
  unfold xAt
  rw [dite_eq_left h]

theorem wordOf_nodup (c : Ctx) {n : ℕ} (x : Fin n → ZMod 2) (v : ℕ) : (wordOf c x v).Nodup := by
  unfold wordOf
  exact List.Nodup.filter _ List.nodup_range

theorem wordOf_sorted (c : Ctx) {n : ℕ} (x : Fin n → ZMod 2) (v : ℕ) :
    (wordOf c x v).Pairwise (· < ·) := by
  unfold wordOf
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_activeOf {c : Ctx} {X : ℕ → List ℕ} {v : ℕ} :
    v ∈ activeOf c X ↔ v < c.NS ∧ X v ≠ [] := by
  unfold activeOf
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rw [h] at h2
    exact absurd h2 (by decide)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hX : X v with
    | nil => exact absurd hX h2
    | cons a l => rfl

/-! ### The cyclic shift of positions -/

/-- `k`-fold shift of a position: `M f + t ↦ M f + (t + k) mod M`. -/
def shK (M k g : ℕ) : ℕ := M * (g / M) + (g % M + k) % M

theorem shG_eq (M g : ℕ) : shG M g = shK M 1 g := rfl

theorem shK_div {M : ℕ} (hM : 0 < M) (k g : ℕ) : shK M k g / M = g / M := by
  unfold shK
  rw [Nat.mul_add_div hM, Nat.div_eq_of_lt (Nat.mod_lt _ hM), Nat.add_zero]

theorem shK_mod (M k g : ℕ) : shK M k g % M = (g % M + k) % M := by
  unfold shK
  rw [Nat.mul_add_mod, Nat.mod_mod]

theorem shK_shK {M : ℕ} (hM : 0 < M) (j k g : ℕ) : shK M j (shK M k g) = shK M (k + j) g := by
  have h1 := shK_div hM k g
  have h2 := shK_mod M k g
  show M * (shK M k g / M) + (shK M k g % M + j) % M = M * (g / M) + (g % M + (k + j)) % M
  rw [h1, h2, Nat.mod_add_mod, Nat.add_assoc]

theorem shK_of_mod {M k : ℕ} (hk : k % M = 0) (g : ℕ) : shK M k g = g := by
  unfold shK
  rw [Nat.add_mod, hk, Nat.add_zero]
  simp only [Nat.mod_mod]
  exact Nat.div_add_mod g M

theorem inv_mod {M : ℕ} (hM : 0 < M) (k : ℕ) : (k + (M - k % M)) % M = 0 := by
  have h1 := Nat.div_add_mod k M
  have h2 := Nat.mod_lt k hM
  have h3 : k + (M - k % M) = M * (k / M + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h3]
  exact Nat.mul_mod_right _ _

theorem shK_inj {M : ℕ} (hM : 0 < M) (k : ℕ) {g g' : ℕ} (h : shK M k g = shK M k g') :
    g = g' := by
  have h1 : shK M (M - k % M) (shK M k g) = g := by
    rw [shK_shK hM, shK_of_mod (inv_mod hM k)]
  have h2 : shK M (M - k % M) (shK M k g') = g' := by
    rw [shK_shK hM, shK_of_mod (inv_mod hM k)]
  calc g = shK M (M - k % M) (shK M k g) := h1.symm
    _ = shK M (M - k % M) (shK M k g') := by rw [h]
    _ = g' := h2

theorem shK_lt {M n : ℕ} (hM : 0 < M) (hn : n % M = 0) (k : ℕ) {g : ℕ} (hg : g < n) :
    shK M k g < n := by
  have h1 := Nat.div_add_mod n M
  rw [hn, Nat.add_zero] at h1
  have h2 : g / M < n / M := by
    apply Nat.div_lt_of_lt_mul
    rw [h1]
    exact hg
  have h3 : M * (g / M + 1) ≤ M * (n / M) := Nat.mul_le_mul_left M h2
  rw [Nat.mul_add, Nat.mul_one] at h3
  have h4 := Nat.mod_lt (g % M + k) hM
  unfold shK
  omega

theorem le_shK {M n : ℕ} (hn : n % M = 0) (k : ℕ) {g : ℕ} (hg : n ≤ g) : n ≤ shK M k g := by
  have h1 := Nat.div_add_mod n M
  rw [hn, Nat.add_zero] at h1
  have h2 : n / M ≤ g / M := Nat.div_le_div_right hg
  have h3 : M * (n / M) ≤ M * (g / M) := Nat.mul_le_mul_left M h2
  unfold shK
  omega

/-- The shift as a permutation of the qubits `0 … n - 1`, for `M ∣ n`. -/
def tau {M n : ℕ} (hM : 0 < M) (hn : n % M = 0) : Equiv.Perm (Fin n) where
  toFun g := ⟨shK M 1 g.val, shK_lt hM hn 1 g.isLt⟩
  invFun g := ⟨shK M (M - 1 % M) g.val, shK_lt hM hn _ g.isLt⟩
  left_inv g := by
    apply Fin.ext
    show shK M (M - 1 % M) (shK M 1 g.val) = g.val
    rw [shK_shK hM, shK_of_mod (inv_mod hM 1)]
  right_inv g := by
    apply Fin.ext
    show shK M 1 (shK M (M - 1 % M) g.val) = g.val
    rw [shK_shK hM, Nat.add_comm (M - 1 % M) 1, shK_of_mod (inv_mod hM 1)]

/-- If the shift maps every row of a list to a row of the list (as sets), it maps the family of
rows into itself. -/
theorem rows_into {M n : ℕ} (hM : 0 < M) (hn : n % M = 0) (R : List (List ℕ))
    (h : ∀ r ∈ R, ∃ r' ∈ R, sameSet (r.map (shG M)) r' = true) :
    ∀ i : Fin R.length, ∃ j : Fin R.length,
      rowSet n (R.get j) = (rowSet n (R.get i)).map (tau hM hn).toEmbedding := by
  intro i
  obtain ⟨r', hr', hsame⟩ := h (R.get i) (List.get_mem R i)
  obtain ⟨j, hj⟩ := List.get_of_mem hr'
  refine ⟨j, ?_⟩
  rw [hj]
  ext q
  rw [mem_rowSet, Finset.mem_map, ← sameSet_iff hsame q.val, List.mem_map]
  constructor
  · rintro ⟨g, hg, hgq⟩
    have hgn : g < n := by
      by_contra hcon
      have h1 := le_shK (M := M) hn 1 (Nat.le_of_not_lt hcon)
      have h2 : shK M 1 g = q.val := hgq
      have h3 := q.isLt
      omega
    refine ⟨⟨g, hgn⟩, mem_rowSet.2 hg, ?_⟩
    apply Fin.ext
    exact hgq
  · rintro ⟨p, hp, hpq⟩
    refine ⟨p.val, mem_rowSet.1 hp, ?_⟩
    rw [← hpq]
    rfl

theorem isMin_permute {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q} {σ : Equiv.Perm Q}
    (hσ : C.IsAut σ) {y : Q → ZMod 2} (hy : C.IsMinLogical y) :
    C.IsMinLogical (permute σ y) := by
  refine ⟨(hσ.isLogical_permute y).2 hy.1, fun w hw => ?_⟩
  rw [wt_permute]
  exact hy.2 w hw

/-- If `y` is `x` moved by `k` positions on slice `v`, the word of `y` in the slice is the image
of the word of `x`. -/
theorem wordOf_shift {c : Ctx} {n M : ℕ} (hM : 0 < M) (x y : Fin n → ZMod 2) (k v : ℕ)
    (hlt : ∀ j l, l < (c.tab v).nQ → shK M j l < (c.tab v).nQ)
    (hyx : ∀ l, l < (c.tab v).nQ → xAt y ((c.tab v).q (shK M k l)) = xAt x ((c.tab v).q l)) :
    (∀ l, l ∈ wordOf c x v → shK M k l ∈ wordOf c y v) ∧
      (∀ l', l' ∈ wordOf c y v → ∃ l, l ∈ wordOf c x v ∧ shK M k l = l') ∧
      (wordOf c y v).length = (wordOf c x v).length := by
  have ha : ∀ l, l ∈ wordOf c x v → shK M k l ∈ wordOf c y v := by
    intro l hl
    rw [mem_wordOf] at hl ⊢
    refine ⟨hlt k l hl.1, ?_⟩
    rw [hyx l hl.1]
    exact hl.2
  have hb : ∀ l', l' ∈ wordOf c y v → ∃ l, l ∈ wordOf c x v ∧ shK M k l = l' := by
    intro l' hl'
    rw [mem_wordOf] at hl'
    have e : shK M k (shK M (M - k % M) l') = l' := by
      rw [shK_shK hM, Nat.add_comm (M - k % M) k, shK_of_mod (inv_mod hM k)]
    refine ⟨shK M (M - k % M) l', ?_, e⟩
    rw [mem_wordOf]
    refine ⟨hlt _ l' hl'.1, ?_⟩
    rw [← hyx _ (hlt _ l' hl'.1), e]
    exact hl'.2
  refine ⟨ha, hb, ?_⟩
  have hfin : (wordOf c y v).toFinset = (wordOf c x v).toFinset.image (shK M k) := by
    ext l'
    rw [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨l, hl, e⟩ := hb l' h
      exact ⟨l, List.mem_toFinset.2 hl, e⟩
    · rintro ⟨l, hl, e⟩
      rw [← e]
      exact ha l (List.mem_toFinset.1 hl)
  rw [← List.toFinset_card_of_nodup (wordOf_nodup c y v),
    ← List.toFinset_card_of_nodup (wordOf_nodup c x v), hfin]
  exact Finset.card_image_of_injective _ (fun _ _ h => shK_inj hM k h)

end Wlog

/-! ### The two lemmas -/

/-- A minimum-weight logical occupies a single slice or two neighbouring slices. -/
theorem admissible_of_min {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (x : Fin f.n → ZMod 2)
    (hx : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x) :
    admissible c (activeOf c (wordOf c x)) = true := by
  obtain ⟨hn, hbij, hcov, hrows, _⟩ := Wlog.checkCtx_parts hc
  obtain ⟨hbij1, hbij2⟩ := Wlog.chkBij_spec hbij
  by_cases hN : ∃ u, u ∈ activeOf c (wordOf c x) ∧ ∃ e, e < (c.tab u).E ∧
      (c.tab u).neiAt e ∈ activeOf c (wordOf c x)
  · -- two neighbouring slices are active
    obtain ⟨u, hu, e, he, hmem⟩ := hN
    unfold admissible
    rw [Bool.or_eq_true]
    right
    rw [List.any_eq_true]
    refine ⟨u, hu, ?_⟩
    rw [List.any_eq_true]
    exact ⟨e, List.mem_range.2 he, List.contains_iff_mem.2 hmem⟩
  · -- no two active slices are neighbours: every row meets at most one active slice
    have hrow : ∀ k, ∀ q ∈ checks f sec k, ∀ q' ∈ checks f sec k,
        c.slAt q.val ∈ (activeOf c (wordOf c x)).toFinset →
        c.slAt q'.val ∈ (activeOf c (wordOf c x)).toFinset → c.slAt q.val = c.slAt q'.val := by
      intro k q hq q' hq' hA hA'
      rw [List.mem_toFinset] at hA hA'
      have hq1 : q ∈ rowSet f.n ((hRows f sec).get k) := hq
      have hq1' : q' ∈ rowSet f.n ((hRows f sec).get k) := hq'
      obtain ⟨v, e, b, hv, he, hb, hrow⟩ := Wlog.chkCover_spec hcov k.val k.isLt
      have hget : (hRows f sec).getD ((c.tab v).rowAt e b) [] = (hRows f sec).get k := by
        rw [hrow]
        exact List.getD_eq_get (hRows f sec) [] k
      have h1 := Wlog.chkRows_slice hrows hv he hb (g := q.val)
        (by rw [hget]; exact mem_rowSet.1 hq1)
      have h2 := Wlog.chkRows_slice hrows hv he hb (g := q'.val)
        (by rw [hget]; exact mem_rowSet.1 hq1')
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [h1, h2]
      · exfalso
        apply hN
        exact ⟨v, by rw [← h1]; exact hA, e, he, by rw [← h2]; exact hA'⟩
      · exfalso
        apply hN
        exact ⟨v, by rw [← h2]; exact hA', e, he, by rw [← h1]; exact hA⟩
      · rw [h1, h2]
    -- the slice of a qubit in the support is active
    have hsupp : ∀ q : Fin f.n, x q ≠ 0 →
        c.slAt q.val ∈ (activeOf c (wordOf c x)).toFinset := by
      intro q hq
      rw [List.mem_toFinset, Wlog.mem_activeOf]
      have hqn : q.val < c.n := by
        rw [hn]
        exact q.isLt
      obtain ⟨h1, h2, h3⟩ := hbij1 q.val hqn
      refine ⟨h1, List.ne_nil_of_mem (a := c.locAt q.val) ?_⟩
      rw [Wlog.mem_wordOf]
      refine ⟨h2, ?_⟩
      rw [h3, Wlog.xAt_of_lt q.isLt]
      exact hq
    -- one slice carries a logical of weight at most `wt x`, hence all of `x`
    obtain ⟨i, hi, hlog, hw⟩ := Code08.exists_logical_block
      (C := Sector.ofChecks (checks f sec) (stabs f sec) comm) (checks f sec) rfl
      (fun q : Fin f.n => c.slAt q.val) (activeOf c (wordOf c x)).toFinset hrow hx.1 hsupp
    have hweq : wt (Code08.piece (fun q : Fin f.n => c.slAt q.val) x i) = wt x :=
      le_antisymm hw (hx.2 _ hlog)
    have hsub : supp (Code08.piece (fun q : Fin f.n => c.slAt q.val) x i) ⊆ supp x := by
      rw [Code08.supp_piece]
      exact Finset.filter_subset _ _
    have hcard : (supp x).card ≤
        (supp (Code08.piece (fun q : Fin f.n => c.slAt q.val) x i)).card := by
      have h := le_of_eq hweq.symm
      unfold wt at h
      exact h
    have hseq : supp (Code08.piece (fun q : Fin f.n => c.slAt q.val) x i) = supp x :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hall : ∀ v, v ∈ activeOf c (wordOf c x) → v = i := by
      intro v hv
      rw [Wlog.mem_activeOf] at hv
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hv.2
      rw [Wlog.mem_wordOf] at hl
      obtain ⟨h1, h2, _⟩ := hbij2 v hv.1 l hl.1
      have hg : (c.tab v).q l < f.n := by
        rw [← hn]
        exact h1
      have hx0 : x ⟨(c.tab v).q l, hg⟩ ≠ 0 := by
        rw [← Wlog.xAt_of_lt (x := x) hg]
        exact hl.2
      have hmem : (⟨(c.tab v).q l, hg⟩ : Fin f.n) ∈ supp x := mem_supp.2 hx0
      rw [← hseq, Code08.supp_piece, Finset.mem_filter] at hmem
      have h3 : c.slAt ((c.tab v).q l) = i := hmem.2
      rw [← h2]
      exact h3
    have hi' : i ∈ activeOf c (wordOf c x) := List.mem_toFinset.1 hi
    have hAeq : (activeOf c (wordOf c x)).toFinset = {i} := by
      ext v
      rw [List.mem_toFinset, Finset.mem_singleton]
      exact ⟨hall v, fun h => by rw [h]; exact hi'⟩
    have hnodup : (activeOf c (wordOf c x)).Nodup := by
      unfold activeOf
      exact List.Nodup.filter _ List.nodup_range
    have hlen : (activeOf c (wordOf c x)).length = 1 := by
      rw [← List.toFinset_card_of_nodup hnodup, hAeq, Finset.card_singleton]
    unfold admissible
    rw [Bool.or_eq_true]
    left
    exact beq_iff_eq.2 hlen

/-- If the shift is used, a minimum-weight logical can be translated so that a given non-empty
slice has its least position at `t = 0`; the slice weights do not change. -/
theorem exists_normal {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (hs : c.shift = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (x : Fin f.n → ZMod 2)
    (hx : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x)
    (v0 : ℕ) (hv0 : wordOf c x v0 ≠ []) :
    ∃ x' : Fin f.n → ZMod 2, (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x' ∧
      (∀ v, (wordOf c x' v).length = (wordOf c x v).length) ∧
      ∃ q r, wordOf c x' v0 = q :: r ∧ q % c.M = 0 := by
  obtain ⟨hn, hbij, _, _, hc9⟩ := Wlog.checkCtx_parts hc
  have hsh : shiftOK f.n (hRows f sec) (sRows f sec) c = true := by
    rw [hs] at hc9
    simpa using hc9
  obtain ⟨hM, hnM, hH, hS, hq⟩ := Wlog.shiftOK_spec hsh
  obtain ⟨_, hbij2⟩ := Wlog.chkBij_spec hbij
  -- the shift is a symmetry of the sector
  have hr1 : ∀ i, ∃ j, checks f sec j = (checks f sec i).map (Wlog.tau hM hnM).toEmbedding :=
    Wlog.rows_into hM hnM (hRows f sec) hH
  have hr2 : ∀ i, ∃ j, stabs f sec j = (stabs f sec i).map (Wlog.tau hM hnM).toEmbedding :=
    Wlog.rows_into hM hnM (sRows f sec) hS
  have haut : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsAut (Wlog.tau hM hnM) :=
    Code08.isAut_ofChecks _ _ comm (Wlog.tau hM hnM)
      (Code08.rowsOnto_of_into _ _ hr1) (Code08.rowsOnto_of_into _ _ hr2)
  -- shifted positions stay inside the slice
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
  -- `k` shifts of `x`
  have hiter : ∀ k, ∃ y : Fin f.n → ZMod 2,
      (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical y ∧
      ∀ v, v < c.NS → ∀ l, l < (c.tab v).nQ →
        xAt y ((c.tab v).q (Wlog.shK c.M k l)) = xAt x ((c.tab v).q l) := by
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
  -- `v0` is a slice of the table
  have hv0' : v0 < c.NS := by
    by_contra hcon
    apply hv0
    unfold wordOf
    simp only [Wlog.tab_nQ_of_le (Nat.le_of_not_lt hcon), List.range_zero, List.filter_nil]
  obtain ⟨q0, r0, hW⟩ := List.exists_cons_of_ne_nil hv0
  obtain ⟨y, hy, hyx⟩ := hiter (c.M - q0 % c.M)
  obtain ⟨ha, hb, hlen⟩ := Wlog.wordOf_shift hM x y (c.M - q0 % c.M) v0
    (fun j l hl => hlt j v0 hv0' l hl) (hyx v0 hv0')
  refine ⟨y, hy, ?_, ?_⟩
  · intro v
    by_cases hv : v < c.NS
    · exact (Wlog.wordOf_shift hM x y (c.M - q0 % c.M) v (fun j l hl => hlt j v hv l hl)
        (hyx v hv)).2.2
    · unfold wordOf
      simp only [Wlog.tab_nQ_of_le (Nat.le_of_not_lt hv), List.range_zero, List.filter_nil]
  · have hne : wordOf c y v0 ≠ [] := by
      intro h
      rw [h, hW] at hlen
      exact Nat.succ_ne_zero r0.length hlen.symm
    obtain ⟨q, r, hW'⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨q, r, hW', ?_⟩
    have hsx := Wlog.wordOf_sorted c x v0
    have hsy := Wlog.wordOf_sorted c y v0
    rw [hW] at hsx
    rw [hW'] at hsy
    -- the image of the least position `q0` is `M (q0 / M)`
    have h0mem : Wlog.shK c.M (c.M - q0 % c.M) q0 ∈ wordOf c y v0 :=
      ha q0 (by rw [hW]; exact List.mem_cons.2 (Or.inl rfl))
    have h0val : Wlog.shK c.M (c.M - q0 % c.M) q0 = c.M * (q0 / c.M) := by
      unfold Wlog.shK
      have h1 := Nat.mod_lt q0 hM
      have e : q0 % c.M + (c.M - q0 % c.M) = c.M := by omega
      rw [e, Nat.mod_self, Nat.add_zero]
    -- the least position `q` of the new word is the image of some `l ≥ q0`
    obtain ⟨l, hl, hlq⟩ := hb q (by rw [hW']; exact List.mem_cons.2 (Or.inl rfl))
    have hl0 : q0 ≤ l := by
      rw [hW] at hl
      rcases List.mem_cons.1 hl with h | h
      · exact le_of_eq h.symm
      · exact le_of_lt (List.rel_of_pairwise_cons hsx h)
    have hge : c.M * (q0 / c.M) ≤ q := by
      rw [← hlq]
      have h1 : c.M * (q0 / c.M) ≤ c.M * (l / c.M) :=
        Nat.mul_le_mul_left _ (Nat.div_le_div_right hl0)
      unfold Wlog.shK
      omega
    have hle : q ≤ c.M * (q0 / c.M) := by
      rw [← h0val]
      rw [hW'] at h0mem
      rcases List.mem_cons.1 h0mem with h | h
      · exact le_of_eq h.symm
      · exact le_of_lt (List.rel_of_pairwise_cons hsy h)
    have hqv : q = c.M * (q0 / c.M) := le_antisymm hle hge
    rw [hqv]
    exact Nat.mul_mod_right _ _

end QEDVerify.Check08

#print axioms QEDVerify.Check08.admissible_of_min
#print axioms QEDVerify.Check08.exists_normal
