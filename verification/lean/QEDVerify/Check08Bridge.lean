/-
Verified checker for the "slices with a shared budget" search: the bridge between an operator
`x : Fin f.n → ZMod 2` of the file and the slice words the search works with.

For tables `c` that pass `checkCtx f sec c`:
* `wordOf_sorted`, `wordOf_lt` — the slice words of `x` are increasing lists of local qubits;
* `wordOf_cells` — if `x` has zero syndrome, the two slices of every cell contribute the same
  syndrome to it (cell decomposition, C8-R1);
* `wordOf_weight` — the slice weights add up to the weight of `x` (C8-R17);
* `vecOf_fullMask` — the union of the slice words, as a mask, is `x` again;
* `inSpan_sound` — a mask accepted by `inSpan` is a sum of stabilizer rows (C8-R19, the
  direction the checker needs);
* `comm_of_commOK` — the commutation test `commOK` gives the hypothesis `comm` of
  `Sector.ofChecks`, for both sectors.

Only the checks `chkBij`, `chkPair`, `chkRows`, `chkCols`, `chkPiv` of `checkCtx` are used here.
-/
import QEDVerify.Check08Spec

namespace QEDVerify.Check08

open QEDVerify

namespace Bridge

/-! ### Booleans -/

theorem and_true' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  revert h
  revert a b
  decide

theorem z2_eq_of_add {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert h
  revert a b
  decide

theorem bne_or {a b : ℕ} {p : Bool} (h : (a != b || p) = true) (hab : a = b) : p = true := by
  rw [Bool.or_eq_true, bne_iff_ne] at h
  rcases h with h | h
  · exact absurd hab h
  · exact h

theorem beq_or {a b d : ℕ} (h : (a == b || a == d) = true) : a = b ∨ a = d := by
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact h

theorem not_or {p q : Bool} (h : (!p || q) = true) (hp : p = true) : q = true := by
  revert h hp
  revert p q
  decide

theorem allR_iff {n : ℕ} {p : ℕ → Bool} : allR n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allR
  rw [List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.2 hi), fun h i hi => h i (List.mem_range.1 hi)⟩

/-! ### The parts of `checkCtx` -/

theorem ctx_parts {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true) :
    c.n = f.n ∧ chkBij c = true ∧ chkPair c = true ∧ chkRows (hRows f sec) c = true ∧
      chkCols c = true ∧ chkPiv (sRows f sec) c = true := by
  unfold checkCtx at hc
  obtain ⟨h8, -⟩ := and_true' hc
  obtain ⟨h7, hpiv⟩ := and_true' h8
  obtain ⟨h6, -⟩ := and_true' h7
  obtain ⟨h5, hcols⟩ := and_true' h6
  obtain ⟨h4, hrows⟩ := and_true' h5
  obtain ⟨h3, -⟩ := and_true' h4
  obtain ⟨h2, hpair⟩ := and_true' h3
  obtain ⟨hn, hbij⟩ := and_true' h2
  exact ⟨beq_iff_eq.1 hn, hbij, hpair, hrows, hcols, hpiv⟩

theorem bij1 {c : Ctx} (h : chkBij c = true) {g : ℕ} (hg : g < c.n) :
    c.slAt g < c.NS ∧ c.locAt g < (c.tab (c.slAt g)).nQ ∧
      (c.tab (c.slAt g)).q (c.locAt g) = g := by
  unfold chkBij at h
  have h1 := allR_iff.1 (and_true' h).1 g hg
  obtain ⟨h2, h3⟩ := and_true' h1
  obtain ⟨h4, h5⟩ := and_true' h2
  exact ⟨of_decide_eq_true h4, of_decide_eq_true h5, beq_iff_eq.1 h3⟩

theorem bij2 {c : Ctx} (h : chkBij c = true) {v l : ℕ} (hv : v < c.NS)
    (hl : l < (c.tab v).nQ) :
    (c.tab v).q l < c.n ∧ c.slAt ((c.tab v).q l) = v ∧ c.locAt ((c.tab v).q l) = l := by
  unfold chkBij at h
  have h0 := allR_iff.1 (and_true' h).2 v hv
  have h1 := allR_iff.1 h0 l hl
  obtain ⟨h2, h3⟩ := and_true' h1
  obtain ⟨h4, h5⟩ := and_true' h2
  exact ⟨of_decide_eq_true h4, beq_iff_eq.1 h5, beq_iff_eq.1 h3⟩

theorem pair_facts {c : Ctx} (h : chkPair c = true) {v e : ℕ} (hv : v < c.NS)
    (he : e < (c.tab v).E) :
    (c.tab v).neiAt e < c.NS ∧ (c.tab v).revAt e < (c.tab ((c.tab v).neiAt e)).E ∧
      (c.tab ((c.tab v).neiAt e)).neiAt ((c.tab v).revAt e) = v ∧
      (c.tab v).neiAt e ≠ v ∧
      (c.tab ((c.tab v).neiAt e)).rowsAt ((c.tab v).revAt e) = (c.tab v).rowsAt e := by
  unfold chkPair at h
  have h0 := allR_iff.1 h v hv
  have h1 := allR_iff.1 h0 e he
  obtain ⟨h2, hrows⟩ := and_true' h1
  obtain ⟨h3, hne⟩ := and_true' h2
  obtain ⟨h4, -⟩ := and_true' h3
  obtain ⟨h5, hnei⟩ := and_true' h4
  obtain ⟨hu, he'⟩ := and_true' h5
  exact ⟨of_decide_eq_true hu, of_decide_eq_true he', beq_iff_eq.1 hnei, bne_iff_ne.1 hne,
    beq_iff_eq.1 hrows⟩

theorem rows_facts {H : List (List ℕ)} {c : Ctx} (h : chkRows H c = true) {v e b : ℕ}
    (hv : v < c.NS) (he : e < (c.tab v).E) (hb : b < ((c.tab v).rowsAt e).size) :
    (∀ g ∈ H.getD ((c.tab v).rowAt e b) [],
        (c.slAt g = v ∨ c.slAt g = (c.tab v).neiAt e) ∧
          (c.slAt g = v → ((c.tab v).c (c.locAt g) e).testBit b = true)) ∧
      (∀ l, l < (c.tab v).nQ → ((c.tab v).c l e).testBit b = true →
        (c.tab v).q l ∈ H.getD ((c.tab v).rowAt e b) []) := by
  unfold chkRows at h
  have h0 := allR_iff.1 h v hv
  have h1 := allR_iff.1 h0 e he
  have h2 := allR_iff.1 h1 b hb
  obtain ⟨h3, h4⟩ := and_true' h2
  constructor
  · intro g hg
    have h5 := List.all_eq_true.1 h3 g hg
    obtain ⟨h6, h7⟩ := and_true' h5
    obtain ⟨-, h8⟩ := and_true' h6
    exact ⟨beq_or h8, fun hgv => bne_or h7 hgv⟩
  · intro l hl hbit
    have h5 := allR_iff.1 h4 l hl
    exact List.contains_iff_mem.1 (not_or h5 hbit)

theorem cols_fact {c : Ctx} (h : chkCols c = true) {v e l : ℕ} (hv : v < c.NS)
    (he : e < (c.tab v).E) (hl : l < (c.tab v).nQ) :
    (c.tab v).c l e >>> ((c.tab v).rowsAt e).size = 0 := by
  unfold chkCols at h
  have h0 := allR_iff.1 h v hv
  have h1 := allR_iff.1 h0 e he
  have h2 := allR_iff.1 h1 l hl
  exact beq_iff_eq.1 (and_true' (and_true' (and_true' (and_true' h2).1).1).1).1

theorem piv_fact {S : List (List ℕ)} {c : Ctx} (h : chkPiv S c = true) {i : ℕ}
    (hi : i < c.piv.size) : c.piv.getD i 0 = xorSel S (c.pcomb.getD i 0) := by
  unfold chkPiv at h
  exact beq_iff_eq.1 (allR_iff.1 h i hi)

/-! ### Masks -/

theorem testBit_one_shiftLeft (k i : ℕ) : (1 <<< k).testBit i = true ↔ k = i := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

theorem testBit_foldl_or {α : Type} (g : α → ℕ) (i : ℕ) :
    ∀ (l : List α) (a : ℕ), (l.foldl (fun a v => a ||| g v) a).testBit i = true ↔
      (a.testBit i = true ∨ ∃ v ∈ l, (g v).testBit i = true) := by
  intro l
  induction l with
  | nil =>
    intro a
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | ⟨v, hv, -⟩)
      · exact h
      · exact absurd hv List.not_mem_nil
  | cons x r ih =>
    intro a
    have h0 := ih (a ||| g x)
    rw [Nat.testBit_or, Bool.or_eq_true] at h0
    constructor
    · intro h
      rcases h0.1 h with (h | h) | ⟨v, hv, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_self, h⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, h⟩
    · rintro (h | ⟨v, hv, h⟩)
      · exact h0.2 (Or.inl (Or.inl h))
      · rcases List.mem_cons.1 hv with hvx | hv'
        · rw [hvx] at h
          exact h0.2 (Or.inl (Or.inr h))
        · exact h0.2 (Or.inr ⟨v, hv', h⟩)

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  have h0 := testBit_foldl_or (fun q => 1 <<< q) i l 0
  constructor
  · intro h
    rcases h0.1 h with h | ⟨v, hv, h⟩
    · rw [Nat.zero_testBit] at h
      exact absurd h Bool.false_ne_true
    · rw [← (testBit_one_shiftLeft v i).1 h]
      exact hv
  · intro h
    exact h0.2 (Or.inr ⟨i, h, (testBit_one_shiftLeft i i).2 rfl⟩)

theorem testBit_bitsOf (t : SliceTab) (L : List ℕ) (i : ℕ) :
    (bitsOf t L).testBit i = true ↔ ∃ l ∈ L, t.q l = i := by
  have h0 := testBit_foldl_or (fun l => 1 <<< t.q l) i L 0
  constructor
  · intro h
    rcases h0.1 h with h | ⟨v, hv, h⟩
    · rw [Nat.zero_testBit] at h
      exact absurd h Bool.false_ne_true
    · exact ⟨v, hv, (testBit_one_shiftLeft _ _).1 h⟩
  · rintro ⟨l, hl, h⟩
    exact h0.2 (Or.inr ⟨l, hl, (testBit_one_shiftLeft _ _).2 h⟩)

theorem testBit_fullMask (c : Ctx) (X : ℕ → List ℕ) (i : ℕ) :
    (fullMask c X).testBit i = true ↔ ∃ v, v < c.NS ∧ ∃ l ∈ X v, (c.tab v).q l = i := by
  have h0 := testBit_foldl_or (fun v => bitsOf (c.tab v) (X v)) i (List.range c.NS) 0
  constructor
  · intro h
    rcases h0.1 h with h | ⟨v, hv, h⟩
    · rw [Nat.zero_testBit] at h
      exact absurd h Bool.false_ne_true
    · exact ⟨v, List.mem_range.1 hv, (testBit_bitsOf _ _ _).1 h⟩
  · rintro ⟨v, hv, h⟩
    exact h0.2 (Or.inr ⟨v, List.mem_range.2 hv, (testBit_bitsOf _ _ _).2 h⟩)

theorem testBit_of_shiftRight_zero {x s b : ℕ} (h : x >>> s = 0) (hb : s ≤ b) :
    x.testBit b = false := by
  have h1 := Nat.testBit_shiftRight (i := s) (j := b - s) x
  rw [h, Nat.zero_testBit, Nat.add_sub_of_le hb] at h1
  exact h1.symm

/-! ### `vecOf` -/

theorem vecOf_zero (n : ℕ) : vecOf n 0 = 0 := by
  funext q
  show (if (0 : ℕ).testBit q.val = true then (1 : ZMod 2) else 0) = 0
  rw [Nat.zero_testBit]
  exact ite_eq_right Bool.false_ne_true

theorem vecOf_xor (n a b : ℕ) : vecOf n (a ^^^ b) = vecOf n a + vecOf n b := by
  funext q
  show (if (a ^^^ b).testBit q.val = true then (1 : ZMod 2) else 0) =
    (if a.testBit q.val = true then (1 : ZMod 2) else 0) +
      (if b.testBit q.val = true then (1 : ZMod 2) else 0)
  rw [Nat.testBit_xor]
  cases a.testBit q.val <;> cases b.testBit q.val <;> decide

theorem vecOf_maskOf (n : ℕ) (row : List ℕ) :
    vecOf n (maskOf row) = indicator (rowSet n row) := by
  funext q
  show (if (maskOf row).testBit q.val = true then (1 : ZMod 2) else 0) =
    if q ∈ rowSet n row then 1 else 0
  by_cases h : q.val ∈ row
  · rw [ite_eq_left ((testBit_maskOf row q.val).2 h), ite_eq_left (mem_rowSet.2 h)]
  · rw [ite_eq_right (fun h' => h ((testBit_maskOf row q.val).1 h')),
      ite_eq_right (fun h' => h (mem_rowSet.1 h'))]

theorem add_add_cancel_z2 {n : ℕ} (a b : Fin n → ZMod 2) : a + b + b = a := by
  funext q
  show a q + b q + b q = a q
  rw [add_assoc, zmod2_add_self, add_zero]

/-! ### Slice words -/

theorem xAt_val {n : ℕ} (x : Fin n → ZMod 2) (q : Fin n) : xAt x q.val = x q := by
  unfold xAt
  rw [dite_eq_left q.isLt]

theorem mem_wordOf {c : Ctx} {n : ℕ} {x : Fin n → ZMod 2} {v l : ℕ} :
    l ∈ wordOf c x v ↔ l < (c.tab v).nQ ∧ xAt x ((c.tab v).q l) ≠ 0 := by
  unfold wordOf
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem sum_map_range (g : ℕ → ℕ) :
    ∀ n, ((List.range n).map g).sum = ∑ v ∈ Finset.range n, g v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- `Bool` to `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bz_xor (p q : Bool) : bz (p ^^ q) = bz p + bz q := by
  cases p <;> cases q <;> decide

theorem bz_inj {p q : Bool} (h : bz p = bz q) : p = q := by
  revert h
  cases p <;> cases q <;> decide

/-- Bit `b` of the syndrome of the word `{l < n : y l ≠ 0}` in cell `e`, as a sum over the
local qubits. -/
theorem sig_filter_range (t : SliceTab) (y : ℕ → ZMod 2) (e b : ℕ) : ∀ n,
    bz ((sigCell t ((List.range n).filter fun l => decide (y l ≠ 0)) e).testBit b) =
      ∑ l ∈ Finset.range n, if (t.c l e).testBit b = true then y l else 0 := by
  intro n
  induction n with
  | zero => simp [sigCell, bz]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, Finset.sum_range_succ, ← ih]
    unfold sigCell
    rw [List.foldl_append]
    by_cases hy : y n = 0
    · have hf : ([n].filter fun l => decide (y l ≠ 0)) = [] := by
        rw [List.filter_cons_of_neg (by simp [hy])]
        rfl
      rw [hf, hy, List.foldl_nil, ite_self, add_zero]
    · have hf : ([n].filter fun l => decide (y l ≠ 0)) = [n] := by
        rw [List.filter_cons_of_pos (by simp [hy])]
        rfl
      rw [hf, zmod2_ne_zero.1 hy, List.foldl_cons, List.foldl_nil, Nat.testBit_xor, bz_xor]
      rfl

/-- The part of a row in slice `w`, summed over the qubits of the file or over the local
qubits of the slice. -/
theorem slice_sum {c : Ctx} {n : ℕ} (hn : c.n = n) (hbij : chkBij c = true)
    (x : Fin n → ZMod 2) (w ew b : ℕ) (hw : w < c.NS) (row : List ℕ)
    (h1 : ∀ g ∈ row, c.slAt g = w → ((c.tab w).c (c.locAt g) ew).testBit b = true)
    (h2 : ∀ l, l < (c.tab w).nQ → ((c.tab w).c l ew).testBit b = true →
      (c.tab w).q l ∈ row) :
    ∑ q ∈ (rowSet n row).filter (fun q => c.slAt q.val = w), x q =
      ∑ l ∈ Finset.range (c.tab w).nQ,
        if ((c.tab w).c l ew).testBit b = true then xAt x ((c.tab w).q l) else 0 := by
  refine Eq.trans ?_ (Finset.sum_filter (fun l => ((c.tab w).c l ew).testBit b = true)
    (fun l => xAt x ((c.tab w).q l)))
  apply Finset.sum_bij (fun q _ => c.locAt q.val)
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    have hq2' : c.slAt q.val = w := hq2
    have hqn : q.val < c.n := by
      rw [hn]
      exact q.isLt
    obtain ⟨-, b2, -⟩ := bij1 hbij hqn
    rw [hq2'] at b2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 b2, h1 q.val (mem_rowSet.1 hq1) hq2'⟩
  · intro q1 hq1 q2 hq2 heq
    have e1 : c.slAt q1.val = w := (Finset.mem_filter.1 hq1).2
    have e2 : c.slAt q2.val = w := (Finset.mem_filter.1 hq2).2
    have b1 := (bij1 hbij (show q1.val < c.n by rw [hn]; exact q1.isLt)).2.2
    have b2 := (bij1 hbij (show q2.val < c.n by rw [hn]; exact q2.isLt)).2.2
    rw [e1] at b1
    rw [e2] at b2
    have heq' : c.locAt q1.val = c.locAt q2.val := heq
    exact Fin.ext (b1.symm.trans ((congrArg (c.tab w).q heq').trans b2))
  · intro l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    have hl1' := Finset.mem_range.1 hl1
    have hl2' : ((c.tab w).c l ew).testBit b = true := hl2
    obtain ⟨b1, b2, b3⟩ := bij2 hbij hw hl1'
    have hlt : (c.tab w).q l < n := by
      rw [← hn]
      exact b1
    exact ⟨⟨(c.tab w).q l, hlt⟩,
      Finset.mem_filter.2 ⟨mem_rowSet.2 (h2 l hl1' hl2'), b2⟩, b3⟩
  · intro q hq
    have e1 : c.slAt q.val = w := (Finset.mem_filter.1 hq).2
    have b1 := (bij1 hbij (show q.val < c.n by rw [hn]; exact q.isLt)).2.2
    rw [e1] at b1
    show x q = xAt x ((c.tab w).q (c.locAt q.val))
    rw [b1, xAt_val]

theorem getD_row (H : List (List ℕ)) (i : ℕ) :
    (∃ hi : i < H.length, H.getD i [] = H.get ⟨i, hi⟩) ∨ H.getD i [] = [] := by
  by_cases hi : i < H.length
  · left
    refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rfl

/-- The cell equation for one cell, with the two slices and cell indices named. -/
theorem cells_aux {f : CodeFile} {sec : Sec} {c : Ctx} (hn : c.n = f.n)
    (hbij : chkBij c = true) (hrows : chkRows (hRows f sec) c = true)
    (hcols : chkCols c = true) (x : Fin f.n → ZMod 2) (hx : x ∈ kerOf (checks f sec))
    (v e u e' : ℕ) (hv : v < c.NS) (he : e < (c.tab v).E) (hu : u < c.NS)
    (he' : e' < (c.tab u).E) (hneiv : (c.tab v).neiAt e = u) (hne : u ≠ v)
    (hrowsEq : (c.tab u).rowsAt e' = (c.tab v).rowsAt e) :
    sigCell (c.tab v) (wordOf c x v) e = sigCell (c.tab u) (wordOf c x u) e' := by
  apply Nat.eq_of_testBit_eq
  intro b
  apply bz_inj
  have hv_sum : bz ((sigCell (c.tab v) (wordOf c x v) e).testBit b) =
      ∑ l ∈ Finset.range (c.tab v).nQ,
        if ((c.tab v).c l e).testBit b = true then xAt x ((c.tab v).q l) else 0 :=
    sig_filter_range (c.tab v) (fun l => xAt x ((c.tab v).q l)) e b (c.tab v).nQ
  have hu_sum : bz ((sigCell (c.tab u) (wordOf c x u) e').testBit b) =
      ∑ l ∈ Finset.range (c.tab u).nQ,
        if ((c.tab u).c l e').testBit b = true then xAt x ((c.tab u).q l) else 0 :=
    sig_filter_range (c.tab u) (fun l => xAt x ((c.tab u).q l)) e' b (c.tab u).nQ
  rw [hv_sum, hu_sum]
  by_cases hb : b < ((c.tab v).rowsAt e).size
  · -- bit `b` belongs to a row of the cell
    have hb' : b < ((c.tab u).rowsAt e').size := by
      rw [hrowsEq]
      exact hb
    obtain ⟨r1, r2⟩ := rows_facts hrows hv he hb
    obtain ⟨r1', r2'⟩ := rows_facts hrows hu he' hb'
    have hrow_eq : (c.tab u).rowAt e' b = (c.tab v).rowAt e b := by
      unfold SliceTab.rowAt
      rw [hrowsEq]
    rw [hrow_eq] at r1' r2'
    rw [hneiv] at r1
    have hpar : parityOn (rowSet f.n ((hRows f sec).getD ((c.tab v).rowAt e b) [])) x = 0 := by
      rcases getD_row (hRows f sec) ((c.tab v).rowAt e b) with ⟨hi, hrow⟩ | hrow
      · rw [hrow]
        exact (Code08.mem_kerOf.1 hx) ⟨(c.tab v).rowAt e b, hi⟩
      · rw [hrow]
        unfold parityOn
        apply Finset.sum_eq_zero
        intro q hq
        exact absurd (mem_rowSet.1 hq) List.not_mem_nil
    generalize (hRows f sec).getD ((c.tab v).rowAt e b) [] = row at r1 r2 r1' r2' hpar
    have hsplit : parityOn (rowSet f.n row) x =
        (∑ q ∈ (rowSet f.n row).filter (fun q => c.slAt q.val = v), x q) +
          ∑ q ∈ (rowSet f.n row).filter (fun q => c.slAt q.val = u), x q := by
      unfold parityOn
      rw [← Finset.sum_filter_add_sum_filter_not (rowSet f.n row) (fun q => c.slAt q.val = v)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      apply Finset.filter_congr
      intro q hq
      constructor
      · intro hnv
        rcases (r1 q.val (mem_rowSet.1 hq)).1 with h | h
        · exact absurd h hnv
        · exact h
      · intro hqu hqv
        exact hne (hqu.symm.trans hqv)
    rw [hsplit, slice_sum hn hbij x v e b hv row (fun g hg => (r1 g hg).2) r2,
      slice_sum hn hbij x u e' b hu row (fun g hg => (r1' g hg).2) r2'] at hpar
    exact z2_eq_of_add hpar
  · -- no row: the bit is zero in every column of both slices
    have hb1 : ((c.tab v).rowsAt e).size ≤ b := Nat.le_of_not_lt hb
    have hb2 : ((c.tab u).rowsAt e').size ≤ b := by
      rw [hrowsEq]
      exact hb1
    have z1 : (∑ l ∈ Finset.range (c.tab v).nQ,
        if ((c.tab v).c l e).testBit b = true then xAt x ((c.tab v).q l) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have h0 := testBit_of_shiftRight_zero (cols_fact hcols hv he (Finset.mem_range.1 hl)) hb1
      rw [h0]
      exact ite_eq_right Bool.false_ne_true
    have z2 : (∑ l ∈ Finset.range (c.tab u).nQ,
        if ((c.tab u).c l e').testBit b = true then xAt x ((c.tab u).q l) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have h0 := testBit_of_shiftRight_zero (cols_fact hcols hu he' (Finset.mem_range.1 hl)) hb2
      rw [h0]
      exact ite_eq_right Bool.false_ne_true
    rw [z1, z2]

/-! ### The stabilizer span -/

theorem vecOf_xorSel_mem (f : CodeFile) (sec : Sec) (comb : ℕ) :
    vecOf f.n (xorSel (sRows f sec) comb) ∈ rowSpace (stabs f sec) := by
  have gen : ∀ (l : List ℕ) (a : ℕ), (∀ k ∈ l, k < (sRows f sec).length) →
      vecOf f.n a ∈ rowSpace (stabs f sec) →
      vecOf f.n (l.foldl (fun a k =>
        if comb.testBit k then a ^^^ maskOf ((sRows f sec).getD k []) else a) a)
        ∈ rowSpace (stabs f sec) := by
    intro l
    induction l with
    | nil =>
      intro a _ ha
      exact ha
    | cons k r ih =>
      intro a hk ha
      have step : vecOf f.n
          (if comb.testBit k = true then a ^^^ maskOf ((sRows f sec).getD k []) else a)
          ∈ rowSpace (stabs f sec) := by
        by_cases hb : comb.testBit k = true
        · rw [ite_eq_left hb, vecOf_xor]
          apply Submodule.add_mem _ ha
          have hlt : k < (sRows f sec).length := hk k List.mem_cons_self
          have hrow : (sRows f sec).getD k [] = (sRows f sec).get ⟨k, hlt⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            rfl
          rw [hrow, vecOf_maskOf]
          exact Submodule.subset_span (s := Set.range fun i => indicator (stabs f sec i))
            ⟨⟨k, hlt⟩, rfl⟩
        · rw [ite_eq_right hb]
          exact ha
      exact ih _ (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')) step
  have h0 : vecOf f.n 0 ∈ rowSpace (stabs f sec) := by
    rw [vecOf_zero]
    exact Submodule.zero_mem _
  exact gen _ 0 (fun k hk => List.mem_range.1 hk) h0

theorem piv_mem {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true) (i : ℕ) :
    vecOf f.n (c.piv.getD i 0) ∈ rowSpace (stabs f sec) := by
  obtain ⟨-, -, -, -, -, hpiv⟩ := ctx_parts hc
  by_cases hi : i < c.piv.size
  · rw [piv_fact hpiv hi]
    exact vecOf_xorSel_mem f sec _
  · have h0 : c.piv.getD i 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl
    rw [h0, vecOf_zero]
    exact Submodule.zero_mem _

theorem reduceW_sound {f : CodeFile} {sec : Sec} {c : Ctx}
    (hpiv : ∀ i, vecOf f.n (c.piv.getD i 0) ∈ rowSpace (stabs f sec)) :
    ∀ (fuel w : ℕ), reduceW c.piv fuel w = true → vecOf f.n w ∈ rowSpace (stabs f sec) := by
  intro fuel
  induction fuel with
  | zero =>
    intro w h
    have h0 : (w == 0) = true := h
    rw [beq_iff_eq.1 h0, vecOf_zero]
    exact Submodule.zero_mem _
  | succ fuel ih =>
    intro w h
    by_cases hw : w = 0
    · rw [hw, vecOf_zero]
      exact Submodule.zero_mem _
    · have h0 : (if w = 0 then true
          else if c.piv.getD w.log2 0 = 0 then false
          else reduceW c.piv fuel (w ^^^ c.piv.getD w.log2 0)) = true := h
      rw [ite_eq_right hw] at h0
      by_cases hp : c.piv.getD w.log2 0 = 0
      · rw [ite_eq_left hp] at h0
        exact absurd h0 Bool.false_ne_true
      · rw [ite_eq_right hp] at h0
        have h1 := ih _ h0
        rw [vecOf_xor] at h1
        have h2 := Submodule.add_mem _ h1 (hpiv w.log2)
        rw [add_add_cancel_z2] at h2
        exact h2

/-! ### Commutation -/

theorem nodup_of_nodupB : ∀ (l : List ℕ), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: r, h => by
    have h' : (!r.contains x && nodupB r) = true := h
    obtain ⟨h1, h2⟩ := and_true' h'
    refine List.nodup_cons.2 ⟨?_, nodup_of_nodupB r h2⟩
    intro hx
    rw [List.contains_iff_mem.2 hx] at h1
    exact Bool.false_ne_true h1

theorem parityOn_indicator' {Q : Type} [Fintype Q] [DecidableEq Q] (s t : Finset Q) :
    parityOn s (indicator t) = ((s ∩ t).card : ZMod 2) := by
  unfold parityOn indicator
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_rowSet {N : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ q ∈ l, q < N) :
    (rowSet N l).card = l.length := by
  have hmap : (rowSet N l).map Fin.valEmbedding = l.toFinset := by
    ext n
    rw [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_rowSet.1 hq
    · intro hn
      exact ⟨⟨n, hlt n hn⟩, mem_rowSet.2 hn, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup hnd]

theorem rowSet_inter {N : ℕ} (a b : List ℕ) :
    rowSet N a ∩ rowSet N b = rowSet N (a.filter fun q => b.contains q) := by
  ext q
  rw [Finset.mem_inter, mem_rowSet, mem_rowSet, mem_rowSet]
  constructor
  · intro h
    exact List.mem_filter.2 ⟨h.1, List.contains_iff_mem.2 h.2⟩
  · intro h
    have h' := List.mem_filter.1 h
    exact ⟨h'.1, List.contains_iff_mem.1 h'.2⟩

/-- The overlap of two rows is even if the count on the lists is. -/
theorem inter_even {N : ℕ} {a b : List ℕ} (hnd : a.Nodup) (hlt : ∀ q ∈ a, q < N)
    (hcnt : (a.countP fun q => b.contains q) % 2 = 0) :
    (((rowSet N a ∩ rowSet N b).card : ℕ) : ZMod 2) = 0 := by
  rw [rowSet_inter, card_rowSet (hnd.filter _) (fun q hq => hlt q (List.mem_filter.1 hq).1),
    ← List.countP_eq_length_filter, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hcnt

theorem rows_ok {n : ℕ} {rows : List (List ℕ)}
    (h : (rows.all fun r => nodupB r && r.all fun q => decide (q < n)) = true) :
    ∀ r ∈ rows, r.Nodup ∧ ∀ q ∈ r, q < n := by
  intro r hr
  obtain ⟨h1, h2⟩ := and_true' (List.all_eq_true.1 h r hr)
  exact ⟨nodup_of_nodupB r h1, fun q hq => of_decide_eq_true (List.all_eq_true.1 h2 q hq)⟩

end Bridge

/-! ## The seven statements used by `Check08Sound` -/

theorem wordOf_sorted (c : Ctx) {n : ℕ} (x : Fin n → ZMod 2) (v : ℕ) :
    (wordOf c x v).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem wordOf_lt (c : Ctx) {n : ℕ} (x : Fin n → ZMod 2) (v : ℕ) :
    ∀ l ∈ wordOf c x v, l < (c.tab v).nQ :=
  fun _ hl => (Bridge.mem_wordOf.1 hl).1

theorem wordOf_cells {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (x : Fin f.n → ZMod 2) (hx : x ∈ kerOf (checks f sec)) :
    ∀ v, v < c.NS → ∀ e, e < (c.tab v).E →
      sigCell (c.tab v) (wordOf c x v) e =
        sigCell (c.tab ((c.tab v).neiAt e)) (wordOf c x ((c.tab v).neiAt e))
          ((c.tab v).revAt e) := by
  obtain ⟨hn, hbij, hpair, hrows, hcols, -⟩ := Bridge.ctx_parts hc
  intro v hv e he
  obtain ⟨hu, he', -, hne, hrowsEq⟩ := Bridge.pair_facts hpair hv he
  exact Bridge.cells_aux hn hbij hrows hcols x hx v e _ _ hv he hu he' rfl hne hrowsEq

theorem wordOf_weight {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (x : Fin f.n → ZMod 2) :
    ((List.range c.NS).map fun v => (wordOf c x v).length).sum = wt x := by
  obtain ⟨hn, hbij, -, -, -, -⟩ := Bridge.ctx_parts hc
  rw [Bridge.sum_map_range]
  have hmaps : ((supp x : Finset (Fin f.n)) : Set (Fin f.n)).MapsTo
      (fun q => c.slAt q.val) (Finset.range c.NS) := by
    intro q _
    have hq : q.val < c.n := by
      rw [hn]
      exact q.isLt
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Bridge.bij1 hbij hq).1)
  unfold wt
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := Finset.mem_range.1 hv
  have hnd : (wordOf c x v).Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  apply Finset.card_bij (fun q _ => c.locAt q.val)
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    have hq2' : c.slAt q.val = v := hq2
    have hqn : q.val < c.n := by
      rw [hn]
      exact q.isLt
    obtain ⟨-, b2, b3⟩ := Bridge.bij1 hbij hqn
    rw [hq2'] at b2 b3
    show c.locAt q.val ∈ (wordOf c x v).toFinset
    rw [List.mem_toFinset, Bridge.mem_wordOf, b3, Bridge.xAt_val]
    exact ⟨b2, mem_supp.1 hq1⟩
  · intro q1 hq1 q2 hq2 heq
    have e1 : c.slAt q1.val = v := (Finset.mem_filter.1 hq1).2
    have e2 : c.slAt q2.val = v := (Finset.mem_filter.1 hq2).2
    have b1 := (Bridge.bij1 hbij (show q1.val < c.n by rw [hn]; exact q1.isLt)).2.2
    have b2 := (Bridge.bij1 hbij (show q2.val < c.n by rw [hn]; exact q2.isLt)).2.2
    rw [e1] at b1
    rw [e2] at b2
    have heq' : c.locAt q1.val = c.locAt q2.val := heq
    exact Fin.ext (b1.symm.trans ((congrArg (c.tab v).q heq').trans b2))
  · intro l hl
    obtain ⟨hl1, hl2⟩ := Bridge.mem_wordOf.1 (List.mem_toFinset.1 hl)
    obtain ⟨b1, b2, b3⟩ := Bridge.bij2 hbij hv' hl1
    have hlt : (c.tab v).q l < f.n := by
      rw [← hn]
      exact b1
    have hxq : x ⟨(c.tab v).q l, hlt⟩ ≠ 0 := by
      have h0 : xAt x ((c.tab v).q l) = x ⟨(c.tab v).q l, hlt⟩ :=
        Bridge.xAt_val x ⟨(c.tab v).q l, hlt⟩
      rw [← h0]
      exact hl2
    exact ⟨⟨(c.tab v).q l, hlt⟩, Finset.mem_filter.2 ⟨mem_supp.2 hxq, b2⟩, b3⟩

theorem vecOf_fullMask {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (x : Fin f.n → ZMod 2) : vecOf f.n (fullMask c (wordOf c x)) = x := by
  obtain ⟨hn, hbij, -, -, -, -⟩ := Bridge.ctx_parts hc
  funext q
  have hq : q.val < c.n := by
    rw [hn]
    exact q.isLt
  have key : (fullMask c (wordOf c x)).testBit q.val = true ↔ x q ≠ 0 := by
    rw [Bridge.testBit_fullMask]
    constructor
    · rintro ⟨v, -, l, hl, hlq⟩
      have h1 := (Bridge.mem_wordOf.1 hl).2
      rw [hlq, Bridge.xAt_val] at h1
      exact h1
    · intro hx
      obtain ⟨h1, h2, h3⟩ := Bridge.bij1 hbij hq
      refine ⟨c.slAt q.val, h1, c.locAt q.val, ?_, h3⟩
      rw [Bridge.mem_wordOf, h3, Bridge.xAt_val]
      exact ⟨h2, hx⟩
  show (if (fullMask c (wordOf c x)).testBit q.val = true then (1 : ZMod 2) else 0) = x q
  by_cases hx : x q = 0
  · rw [ite_eq_right (fun h => key.1 h hx), hx]
  · rw [ite_eq_left (key.2 hx)]
    exact (zmod2_ne_zero.1 hx).symm

theorem inSpan_sound {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true)
    (w : ℕ) : inSpan c w = true → vecOf f.n w ∈ rowSpace (stabs f sec) := by
  intro h
  exact Bridge.reduceW_sound (Bridge.piv_mem hc) (c.n + 1) w h

theorem comm_of_commOK {f : CodeFile} (h : commOK f = true) (sec : Sec) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 := by
  unfold commOK at h
  obtain ⟨h12, h3⟩ := Bridge.and_true' h
  obtain ⟨h1, h2⟩ := Bridge.and_true' h12
  have hx := Bridge.rows_ok h1
  have hz := Bridge.rows_ok h2
  have hcnt : ∀ r ∈ f.hx, ∀ r' ∈ f.hz, (r.countP fun q => r'.contains q) % 2 = 0 := by
    intro r hr r' hr'
    exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 r hr) r' hr')
  intro i k
  cases sec with
  | Z =>
    show parityOn (rowSet f.n (f.hx.get i)) (indicator (rowSet f.n (f.hz.get k))) = 0
    rw [Bridge.parityOn_indicator']
    exact Bridge.inter_even (hx _ (List.get_mem f.hx i)).1 (hx _ (List.get_mem f.hx i)).2
      (hcnt _ (List.get_mem f.hx i) _ (List.get_mem f.hz k))
  | X =>
    show parityOn (rowSet f.n (f.hz.get i)) (indicator (rowSet f.n (f.hx.get k))) = 0
    rw [Bridge.parityOn_indicator', Finset.inter_comm]
    exact Bridge.inter_even (hx _ (List.get_mem f.hx k)).1 (hx _ (List.get_mem f.hx k)).2
      (hcnt _ (List.get_mem f.hx k) _ (List.get_mem f.hz i))

end QEDVerify.Check08

/-! ## Axiom audit -/

#print axioms QEDVerify.Check08.wordOf_sorted
#print axioms QEDVerify.Check08.wordOf_lt
#print axioms QEDVerify.Check08.wordOf_cells
#print axioms QEDVerify.Check08.wordOf_weight
#print axioms QEDVerify.Check08.vecOf_fullMask
#print axioms QEDVerify.Check08.inSpan_sound
#print axioms QEDVerify.Check08.comm_of_commOK
