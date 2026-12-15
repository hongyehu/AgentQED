/-
Adapted for `check07g` (code25) from `Check07Grow.lean`: namespace
`QEDVerify.Check07.G`, `checkInput` -> `checkInputG` (`Check07GDef.lean`), `check07_` -> `check07g_`;
The text below is otherwise that of `Check07Grow.lean`.
-/
/-
Soundness of `check07` (column degree `deg ≥ 3`), part 3: the growth phase.
Ported from `Check06Grow.lean`.  Differences: the odd-count leaf uses the column degree
`(mkCtx f sec).deg` (`InputOK.degq`), there is no third-hit witness, there is the label test
(`labelPrune`, section F2), and the node lemma is split into `grow_branch` (the branching step)
and `grow_node` (the leaves and prunes before it).

`rootPart_sound` (at the end) is proved for one fixed operator `v` satisfying `Target`.  The
auxiliary statements live in the namespace `Grow`:

* A, B: the state arrays (`rd_wr`, …), the fold `updList` behind `togList` / `chgList`, sets of
  qubits given by lists (`card_rowSet`, `countP_eq_card`) and sums of rows (`lsum`);
* `Inv f v s stt`: the state `stt` represents the partial support `s ⊆ supp v`, and the excluded
  qubits are outside `v`;
* D: the leaves `closedOK`, `majViol`, `oddCount` cannot return `true` on a node satisfying `Inv`;
* E: `markAll` preserves `Inv` (the two kinds of witnesses);
* F: `pack` establishes `Packed` (`PackInv`), and `budgetCut` never discards a qubit of `v`;
* F2: the label test `labelPrune` cannot return `true` on a node satisfying `Inv` whose cuts are
  packed (`labelPrune_false`, from `Code07.labelTest_target`; `XNat` is the monoid of the labels,
  `labelPrune_spec` what the test computes);
* G, H: `grow_branch` (the branching over the free qubits of the pivot: `v` extends a child whose
  open nodes are among those of the branching), `grow_node` (one node: it is an open node, or `v`
  extends a child whose open nodes are among those of the node) and `grow_sound` (induction on
  the budget);
* I: `subsRun`, `rootPart`.

A prune inserted in `grow` between the test `left' + 1 < t` and the branching only concerns
`grow_node` (as the label test does): see the comment at the end of its proof (the facts `hI1`,
`hP`, `hb`, `ht`, `hpiv`, `hPle` are available there under these names).

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check07GBase
import QEDVerify.Code07

namespace QEDVerify.Check07.G

open Finset QEDVerify QEDVerify.Code06

namespace Grow

/-! ### A. State arrays -/

theorem size_wr (a : St) (i : ℕ) (x : UInt8) : (wr a i x).size = a.size := by
  obtain ⟨bs⟩ := a
  simp [wr, ByteArray.set!, ByteArray.size]

theorem rd_wr (a : St) (i : ℕ) (x : UInt8) (j : ℕ) :
    rd (wr a i x) j = if i = j ∧ i < a.size then x else rd a j := by
  obtain ⟨bs⟩ := a
  simp only [rd, wr, ByteArray.get!, ByteArray.set!, Array.set!_eq_setIfInBounds,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    ByteArray.size]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < bs.size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem size_zeros (n : ℕ) : (zeros n).size = n := by
  simp [zeros, ByteArray.size]

theorem rd_zeros (n j : ℕ) : rd (zeros n) j = 0 := by
  simp only [rd, zeros, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_replicate]
  by_cases h : j < n
  · simp [h]
  · simp [h]
    rfl

/-! ### Toggling and charging -/

theorem tog_tog (a : UInt8) : tog (tog a) = a := by
  by_cases h0 : a = 0
  · subst h0; decide
  by_cases h4 : a = 4
  · subst h4; decide
  by_cases h3 : a = 3
  · subst h3; decide
  by_cases h5 : a = 5
  · subst h5; decide
  have h : tog a = a := by simp [tog, h0, h4, h3, h5]
  rw [h, h]

theorem iterate_tog (k : ℕ) (a : UInt8) : tog^[k] a = if k % 2 = 1 then tog a else a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : k % 2 = 1
    · have h' : ¬ (k + 1) % 2 = 1 := by omega
      rw [ite_eq_left h, ite_eq_right h', tog_tog]
    · have h' : (k + 1) % 2 = 1 := by omega
      rw [ite_eq_right h, ite_eq_left h']

theorem chg_chg (a : UInt8) : chg (chg a) = chg a := by
  by_cases h : (a == 0 || a == 4 || a == 5) = true
  · have h1 : chg a = 3 := by unfold chg; rw [ite_eq_left h]
    rw [h1]; decide
  · have h1 : chg a = a := by unfold chg; rw [ite_eq_right h]
    rw [h1, h1]

theorem iterate_chg (k : ℕ) (a : UInt8) : chg^[k] a = if k = 0 then a else chg a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ite_eq_right (Nat.succ_ne_zero k)]
    by_cases h : k = 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, chg_chg]

/-- Apply `φ` to the entries listed in `r`, one occurrence after the other. -/
def updList (φ : UInt8 → UInt8) (C : St) (r : List ℕ) : St :=
  r.foldl (fun C x => wr C x (φ (rd C x))) C

theorem size_updList (φ : UInt8 → UInt8) : ∀ (r : List ℕ) (C : St), (updList φ C r).size = C.size
  | [], C => rfl
  | x :: r, C => by
    show (updList φ (wr C x (φ (rd C x))) r).size = C.size
    rw [size_updList φ r, size_wr]

theorem rd_updList (φ : UInt8 → UInt8) : ∀ (r : List ℕ) (C : St), (∀ x ∈ r, x < C.size) → ∀ z,
    rd (updList φ C r) z = φ^[r.count z] (rd C z)
  | [], C, _, z => by simp [updList]
  | x :: r, C, h, z => by
    show rd (updList φ (wr C x (φ (rd C x))) r) z = _
    have hx : x < C.size := h x List.mem_cons_self
    rw [rd_updList φ r _ (fun y hy => by rw [size_wr]; exact h y (List.mem_cons_of_mem _ hy)) z,
      rd_wr]
    by_cases hxz : x = z
    · subst hxz
      rw [ite_eq_left ⟨rfl, hx⟩, List.count_cons_self, Function.iterate_succ_apply]
    · have hc : (x :: r).count z = r.count z := by simp [hxz]
      rw [ite_eq_right (fun hh => hxz hh.1), hc]

theorem foldl_updList (φ : UInt8 → UInt8) (row : ℕ → List ℕ) : ∀ (cut : List ℕ) (C : St),
    cut.foldl (fun C c => updList φ C (row c)) C = updList φ C (cut.flatMap row)
  | [], C => rfl
  | c :: cut, C => by
    rw [List.foldl_cons, foldl_updList φ row cut, List.flatMap_cons]
    unfold updList
    rw [List.foldl_append]

theorem foldl_add_eq (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    l.foldl (fun a c => a + g c) a = a + (l.map g).sum
  | [], a => by simp
  | c :: l, a => by
    rw [List.foldl_cons, foldl_add_eq g l]
    simp [Nat.add_assoc]

/-- Writing the same value at the listed positions. -/
theorem rd_setList (c : UInt8) : ∀ (l : List ℕ) (A : St), (∀ x ∈ l, x < A.size) → ∀ y,
    rd (l.foldl (fun a x => wr a x c) A) y = if y ∈ l then c else rd A y
  | [], A, _, y => by simp
  | x :: l, A, h, y => by
    rw [List.foldl_cons, rd_setList c l _ (fun z hz => by
      rw [size_wr]; exact h z (List.mem_cons_of_mem _ hz)) y, rd_wr]
    have hx : x < A.size := h x List.mem_cons_self
    by_cases hyl : y ∈ l
    · simp [hyl]
    · by_cases hxy : x = y
      · subst hxy; simp [hx]
      · have : ¬ y = x := fun e => hxy e.symm
        simp [hyl, hxy, this]

theorem size_setList (c : UInt8) : ∀ (l : List ℕ) (A : St),
    (l.foldl (fun a x => wr a x c) A).size = A.size
  | [], A => rfl
  | x :: l, A => by rw [List.foldl_cons, size_setList c l, size_wr]

/-! ### B. Sets of qubits given by lists -/

theorem card_rowSet {N : ℕ} : ∀ (l : List ℕ), l.Nodup → (∀ x ∈ l, x < N) →
    (rowSet N l).card = l.length
  | [], _, _ => by simp [rowSet]
  | a :: l, hnd, hlt => by
    have ha : a < N := hlt a List.mem_cons_self
    have h1 : rowSet N (a :: l) = insert ⟨a, ha⟩ (rowSet N l) := by
      ext q
      simp [Fin.ext_iff]
    have h2 : (⟨a, ha⟩ : Fin N) ∉ rowSet N l := by
      rw [mem_rowSet]
      exact (List.nodup_cons.1 hnd).1
    rw [h1, Finset.card_insert_of_notMem h2, card_rowSet l (List.nodup_cons.1 hnd).2
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)), List.length_cons]

/-- A sum over the set of a list without repetition is the sum of the list. -/
theorem sum_rowSet {N : ℕ} {M : Type*} [AddCommMonoid M] (g : ℕ → M) : ∀ (l : List ℕ), l.Nodup →
    (∀ x ∈ l, x < N) → ∑ r ∈ rowSet N l, g r.val = (l.map g).sum
  | [], _, _ => by simp [rowSet]
  | a :: l, hnd, hlt => by
    have ha : a < N := hlt a List.mem_cons_self
    have h1 : rowSet N (a :: l) = insert ⟨a, ha⟩ (rowSet N l) := by
      ext q
      simp [Fin.ext_iff]
    have h2 : (⟨a, ha⟩ : Fin N) ∉ rowSet N l := by
      rw [mem_rowSet]
      exact (List.nodup_cons.1 hnd).1
    rw [h1, Finset.sum_insert h2, sum_rowSet g l (List.nodup_cons.1 hnd).2
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]

theorem countP_eq_card {N : ℕ} (p : ℕ → Bool) (l : List ℕ) (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < N) :
    l.countP p = ((rowSet N l).filter (fun q => p q.val = true)).card := by
  have h1 : (rowSet N l).filter (fun q => p q.val = true) = rowSet N (l.filter p) := by
    ext q
    simp [List.mem_filter]
  rw [h1, card_rowSet _ (hnd.filter p) (fun x hx => hlt x (List.mem_filter.1 hx).1),
    List.countP_eq_length_filter]

/-- The sum (mod 2) of rows whose concatenation is `F`. -/
def lsum (N : ℕ) (F : List ℕ) : Fin N → ZMod 2 := fun q => ((F.count q.val : ℕ) : ZMod 2)

theorem lsum_nil (N : ℕ) : lsum N [] = 0 := by
  funext q
  simp [lsum]

theorem lsum_append (N : ℕ) (r F : List ℕ) (hr : r.Nodup) :
    lsum N (r ++ F) = indicator (rowSet N r) + lsum N F := by
  funext q
  simp only [lsum, Pi.add_apply, List.count_append, Nat.cast_add, indicator, mem_rowSet]
  by_cases h : q.val ∈ r
  · rw [ite_eq_left h, List.count_eq_one_of_mem hr h]
    simp
  · rw [ite_eq_right h, List.count_eq_zero_of_not_mem h]
    simp

theorem lsum_ne_zero {N : ℕ} {F : List ℕ} {q : Fin N} :
    lsum N F q ≠ 0 ↔ F.count q.val % 2 = 1 := by
  show ((F.count q.val : ℕ) : ZMod 2) ≠ 0 ↔ _
  rw [zmod2_ne_zero, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

theorem mem_of_lsum_ne_zero {N : ℕ} {F : List ℕ} {q : Fin N} (h : lsum N F q ≠ 0) :
    q.val ∈ F := by
  have h1 := lsum_ne_zero.1 h
  by_contra hq
  rw [List.count_eq_zero_of_not_mem hq] at h1
  omega

theorem sum_lsum {N : ℕ} (P : Finset (Fin N)) (row : ℕ → List ℕ) : ∀ (cut : List ℕ),
    (∀ c ∈ cut, (row c).Nodup) →
    ∑ q ∈ P, lsum N (cut.flatMap row) q
      = (((cut.map (fun c => (P ∩ rowSet N (row c)).card)).sum : ℕ) : ZMod 2)
  | [], _ => by simp [lsum_nil]
  | c :: cut, h => by
    rw [List.flatMap_cons, lsum_append N _ _ (h c List.mem_cons_self)]
    simp only [Pi.add_apply, Finset.sum_add_distrib, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [sum_indicator, sum_lsum P row cut (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-! ### The rows of `mkCtx` -/

section Rows

variable {f : CodeFile} {sec : Sec}

theorem row_eq_get (f : CodeFile) (sec : Sec) (c : ℕ) (hc : c < (checks f sec).length) :
    (mkCtx f sec).row c = (checks f sec).get ⟨c, hc⟩ := mkCtx_row_fin f sec ⟨c, hc⟩

theorem row_nodup (hin : InputOK f sec) (c : ℕ) (hc : c < (checks f sec).length) :
    ((mkCtx f sec).row c).Nodup := by
  rw [row_eq_get f sec c hc]
  exact hin.row_nodup _ (List.get_mem _ _)

theorem row_lt (hin : InputOK f sec) (c : ℕ) (hc : c < (checks f sec).length) :
    ∀ x ∈ (mkCtx f sec).row c, x < f.n := by
  rw [row_eq_get f sec c hc]
  exact hin.row_lt _ (List.get_mem _ _)

theorem rowSet_row (c : ℕ) (hc : c < (checks f sec).length) :
    rowSet f.n ((mkCtx f sec).row c) = rowsC f sec ⟨c, hc⟩ := by
  ext q
  rw [mem_rowSet]
  exact (mem_rowsC (c := ⟨c, hc⟩)).symm

theorem stabRow_eq_get (f : CodeFile) (sec : Sec) (i : ℕ) (hi : i < (stabs f sec).length) :
    (mkCtx f sec).stabRow i = (stabs f sec).get ⟨i, hi⟩ := mkCtx_stabRow_fin f sec ⟨i, hi⟩

theorem stabRow_nodup (hin : InputOK f sec) (i : ℕ) (hi : i < (stabs f sec).length) :
    ((mkCtx f sec).stabRow i).Nodup := by
  rw [stabRow_eq_get f sec i hi]
  exact hin.stab_nodup _ (List.get_mem _ _)

theorem stabRow_lt (hin : InputOK f sec) (i : ℕ) (hi : i < (stabs f sec).length) :
    ∀ x ∈ (mkCtx f sec).stabRow i, x < f.n := by
  rw [stabRow_eq_get f sec i hi]
  exact hin.stab_lt _ (List.get_mem _ _)

theorem rowSet_stabRow (i : ℕ) (hi : i < (stabs f sec).length) :
    rowSet f.n ((mkCtx f sec).stabRow i) = rowsS f sec ⟨i, hi⟩ := by
  ext q
  rw [mem_rowSet]
  exact (mem_rowsS (i := ⟨i, hi⟩)).symm

theorem mem_halfSet {q : Fin f.n} : q ∈ halfSet f ↔ q.val < (mkCtx f sec).half := by
  simp [halfSet]

theorem stabRow_out (f : CodeFile) (sec : Sec) (i : ℕ) (hi : ¬ i < (stabs f sec).length) :
    (mkCtx f sec).stabRow i = [] := by
  rw [mkCtx_stabRow]
  simp [List.getD_eq_getElem?_getD, not_lt.1 hi]

theorem cnt1_eq {N : ℕ} {A : St} {s : List ℕ} (hone : ∀ y, rd A y = 1 ↔ y ∈ s)
    (r : List ℕ) (hr : r.Nodup) (hlt : ∀ x ∈ r, x < N) :
    cnt1 A r = (rowSet N s ∩ rowSet N r).card := by
  unfold cnt1
  rw [countP_eq_card _ r hr hlt]
  congr 1
  ext q
  simp only [Finset.mem_filter, mem_rowSet, Finset.mem_inter, beq_iff_eq]
  rw [hone q.val]
  exact and_comm

theorem rowOdd_iff {A : St} {s : List ℕ} (hin : InputOK f sec) (hone : ∀ y, rd A y = 1 ↔ y ∈ s)
    (c : ℕ) (hc : c < (checks f sec).length) :
    rowOdd (mkCtx f sec) A c = true ↔ Odd (rowSet f.n s ∩ rowsC f sec ⟨c, hc⟩).card := by
  unfold rowOdd
  rw [cnt1_eq hone _ (row_nodup hin c hc) (row_lt hin c hc), rowSet_row c hc, beq_iff_eq,
    Nat.odd_iff]

theorem lsum_mem_rowSpace (hin : InputOK f sec) : ∀ (combo : List ℕ),
    (∀ i ∈ combo, i < (stabs f sec).length) →
    lsum f.n (combo.flatMap (mkCtx f sec).stabRow) ∈ rowSpace (rowsS f sec)
  | [], _ => by
    rw [List.flatMap_nil, lsum_nil]
    exact Submodule.zero_mem _
  | i :: combo, h => by
    have hi := h i List.mem_cons_self
    rw [List.flatMap_cons, lsum_append _ _ _ (stabRow_nodup hin i hi), rowSet_stabRow i hi]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      (lsum_mem_rowSpace hin combo (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem lsum_isCheck (hin : InputOK f sec) : ∀ (cut : List ℕ),
    (∀ c ∈ cut, c < (checks f sec).length) →
    IsCheck (kerOf (rowsC f sec)) (lsum f.n (cut.flatMap (mkCtx f sec).row))
  | [], _ => by
    rw [List.flatMap_nil, lsum_nil]
    exact isCheck_zero _
  | c :: cut, h => by
    have hc := h c List.mem_cons_self
    rw [List.flatMap_cons, lsum_append _ _ _ (row_nodup hin c hc), rowSet_row c hc]
    exact (isCheck_indicator_kerOf (rowsC f sec) ⟨c, hc⟩).add
      (lsum_isCheck hin cut (fun j hj => h j (List.mem_cons_of_mem _ hj)))

end Rows

/-! ### The invariant of the growth phase -/

/-- The state `stt` represents the partial support `s`, which lies in the operator `v`, and
every qubit marked as excluded is outside `v`. -/
structure Inv (f : CodeFile) (v : Fin f.n → ZMod 2) (s : List ℕ) (stt : St) : Prop where
  size : stt.size = f.n
  lt : ∀ x ∈ s, x < f.n
  sel : ∀ q : Fin f.n, q.val ∈ s → v q ≠ 0
  one : ∀ y, rd stt y = 1 ↔ y ∈ s
  two : ∀ q : Fin f.n, rd stt q.val = 2 → v q = 0
  vals : ∀ y, rd stt y = 0 ∨ rd stt y = 1 ∨ rd stt y = 2
  nodup : s.Nodup

section Invariant

variable {f : CodeFile} {sec : Sec} {v : Fin f.n → ZMod 2} {s : List ℕ} {stt : St}

theorem Inv.sub (h : Inv f v s stt) : rowSet f.n s ⊆ supp v :=
  fun q hq => mem_supp.2 (h.sel q (mem_rowSet.1 hq))

theorem Inv.card (h : Inv f v s stt) : (rowSet f.n s).card = s.length :=
  card_rowSet s h.nodup h.lt

theorem Inv.wr2 (h : Inv f v s stt) (q : Fin f.n) (hq : q.val ∉ s) (hv : v q = 0) :
    Inv f v s (wr stt q.val 2) where
  size := by rw [size_wr, h.size]
  lt := h.lt
  sel := h.sel
  one := by
    intro y
    rw [rd_wr]
    by_cases hqy : q.val = y
    · rw [ite_eq_left ⟨hqy, by rw [h.size]; exact q.isLt⟩]
      constructor
      · intro h2
        exact absurd h2 (by decide)
      · intro h2
        exact absurd (hqy ▸ h2) hq
    · rw [ite_eq_right (fun hh => hqy hh.1)]
      exact h.one y
  two := by
    intro p hp
    rw [rd_wr] at hp
    by_cases hqp : q.val = p.val
    · have : q = p := Fin.ext hqp
      subst this
      exact hv
    · rw [ite_eq_right (fun hh => hqp hh.1)] at hp
      exact h.two p hp
  vals := by
    intro y
    rw [rd_wr]
    split_ifs
    · right; right; rfl
    · exact h.vals y
  nodup := h.nodup

theorem Inv.wr1 (h : Inv f v s stt) (q : Fin f.n) (hq : q.val ∉ s) (hv : v q ≠ 0) :
    Inv f v (q.val :: s) (wr stt q.val 1) where
  size := by rw [size_wr, h.size]
  lt := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact q.isLt
    · exact h.lt x hx
  sel := by
    intro p hp
    rcases List.mem_cons.1 hp with hp | hp
    · have : p = q := Fin.ext hp
      subst this
      exact hv
    · exact h.sel p hp
  one := by
    intro y
    rw [rd_wr, List.mem_cons]
    by_cases hqy : q.val = y
    · rw [ite_eq_left ⟨hqy, by rw [h.size]; exact q.isLt⟩]
      exact ⟨fun _ => Or.inl hqy.symm, fun _ => rfl⟩
    · rw [ite_eq_right (fun hh => hqy hh.1), h.one y]
      exact ⟨Or.inr, fun h2 => h2.resolve_left (fun e => hqy e.symm)⟩
  two := by
    intro p hp
    rw [rd_wr] at hp
    by_cases hqp : q.val = p.val
    · rw [ite_eq_left ⟨hqp, by rw [h.size]; exact q.isLt⟩] at hp
      exact absurd hp (by decide)
    · rw [ite_eq_right (fun hh => hqp hh.1)] at hp
      exact h.two p hp
  vals := by
    intro y
    rw [rd_wr]
    split_ifs
    · right; left; rfl
    · exact h.vals y
  nodup := List.nodup_cons.2 ⟨hq, h.nodup⟩

theorem Inv.fold2 : ∀ (before : List ℕ) (stt : St), Inv f v s stt →
    (∀ y ∈ before, ∃ h : y < f.n, y ∉ s ∧ v ⟨y, h⟩ = 0) →
    Inv f v s (before.foldl (fun a y => wr a y 2) stt)
  | [], _, hI, _ => hI
  | y :: before, stt, hI, h => by
    obtain ⟨hy, hys, hyv⟩ := h y List.mem_cons_self
    exact Inv.fold2 before _ (hI.wr2 ⟨y, hy⟩ hys hyv)
      (fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- One more qubit of `v` outside the partial support costs one unit of weight. -/
theorem Inv.succ_le (h : Inv f v s stt) (q : Fin f.n) (hq : q.val ∉ s) (hv : v q ≠ 0) :
    s.length + 1 ≤ wt v := by
  have h1 : insert q (rowSet f.n s) ⊆ supp v := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact mem_supp.2 hv
    · exact h.sub hz
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem (fun hh => hq (mem_rowSet.1 hh)), h.card] at h2
  exact h2

end Invariant

/-! ### D. Leaves -/

section Leaves

variable {f : CodeFile} {sec : Sec} {v : Fin f.n → ZMod 2} {s : List ℕ} {stt : St} {W : ℕ}
  {root : List ℕ}

theorem target_girth {comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0}
    (hT : Target f sec comm W root v) (h1 : 1 ≤ root.length) :
    ¬ HasPolygon (rowsC f sec) (supp v) (root.length - 1) := by
  rintro ⟨x, c, hc, hl⟩
  have := hT.2.2.2 x c hc
  omega

theorem closedOK_false (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt) (combo : List ℕ) :
    closedOK (mkCtx f sec) s stt (zeros f.n) combo = true → False := by
  intro h
  simp only [closedOK, spanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    mkCtx_stab_size, mkCtx_n, List.mem_range] at h
  obtain ⟨⟨hne, -⟩, hlt, hall⟩ := h
  have hfold : List.foldl (fun T i => togList T ((mkCtx f sec).stabRow i)) (zeros f.n) combo
      = updList tog (zeros f.n) (combo.flatMap (mkCtx f sec).stabRow) :=
    foldl_updList tog _ combo _
  rw [hfold] at hall
  have hFlt : ∀ x ∈ combo.flatMap (mkCtx f sec).stabRow, x < (zeros f.n).size := by
    intro x hx
    rw [size_zeros]
    obtain ⟨i, hi, hxi⟩ := List.mem_flatMap.1 hx
    exact stabRow_lt hin i (hlt i hi) x hxi
  have h04 : tog 0 = 4 := by decide
  have hrd : ∀ x, rd (updList tog (zeros f.n) (combo.flatMap (mkCtx f sec).stabRow)) x
      = if (combo.flatMap (mkCtx f sec).stabRow).count x % 2 = 1 then 4 else 0 := by
    intro x
    rw [rd_updList tog _ _ hFlt x, iterate_tog, rd_zeros, h04]
  have key : ∀ x, x < f.n →
      ((combo.flatMap (mkCtx f sec).stabRow).count x % 2 = 1 ↔ x ∈ s) := by
    intro x hx
    have h1 := hall x hx
    rw [beq_iff_eq, hrd] at h1
    rw [← hI.one x]
    by_cases hc : (combo.flatMap (mkCtx f sec).stabRow).count x % 2 = 1
    · rw [ite_eq_left hc] at h1
      have h2 : (rd stt x == 1) = true := by rw [← h1]; decide
      exact ⟨fun _ => beq_iff_eq.1 h2, fun _ => hc⟩
    · rw [ite_eq_right hc] at h1
      have h2 : (rd stt x == 1) = false := by rw [← h1]; decide
      refine ⟨fun h3 => absurd h3 hc, fun h3 => ?_⟩
      rw [beq_iff_eq.2 h3] at h2
      exact absurd h2 (by decide)
  have hind : indicator (rowSet f.n s) = lsum f.n (combo.flatMap (mkCtx f sec).stabRow) := by
    funext q
    by_cases hq : q.val ∈ s
    · have h4 : lsum f.n (combo.flatMap (mkCtx f sec).stabRow) q ≠ 0 :=
        lsum_ne_zero.2 ((key q.val q.isLt).2 hq)
      rw [zmod2_ne_zero.1 h4]
      simp [indicator, hq]
    · have h4 : lsum f.n (combo.flatMap (mkCtx f sec).stabRow) q = 0 := by
        by_contra h4
        exact hq ((key q.val q.isLt).1 (lsum_ne_zero.1 h4))
      rw [h4]
      simp [indicator, hq]
  have hS : indicator (rowSet f.n s) ∈ rowSpace (rowsS f sec) := by
    rw [hind]
    exact lsum_mem_rowSpace hin combo hlt
  have hmin := hT.1.isMinLogical
  have hu : indicator (rowSet f.n s) ∈ (sectorOf f sec hin.comm).K :=
    (sectorOf f sec hin.comm).S_le_K hS
  have hsub : supp (indicator (rowSet f.n s)) ⊆ supp v := by
    rw [supp_indicator]
    exact hI.sub
  rcases hmin.eq_zero_or_eq_of_supp_subset hu hsub with h0 | h1
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ s := by
      cases s with
      | nil => simp at hne
      | cons a t => exact ⟨a, List.mem_cons_self⟩
    have h2 : indicator (rowSet f.n s) ⟨x, hI.lt x hx⟩ ≠ 0 :=
      indicator_ne_zero.2 (mem_rowSet.2 hx)
    rw [h0] at h2
    exact h2 rfl
  · rw [h1] at hS
    exact hT.1.1.2 hS

/-- The four counts of the majority rule on stabilizer row `i`. -/
theorem stab_counts (hin : InputOK f sec) (hI : Inv f v s stt) (i : ℕ)
    (hi : i < (stabs f sec).length) :
    ((mkCtx f sec).stabRow i).length = wt (indicator (rowsS f sec ⟨i, hi⟩)) ∧
    ((mkCtx f sec).stabRow i).countP (fun x => decide (x < (mkCtx f sec).half))
      = Sector.blockWt (halfSet f) (indicator (rowsS f sec ⟨i, hi⟩)) ∧
    cnt1 stt ((mkCtx f sec).stabRow i) = (rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩).card ∧
    ((mkCtx f sec).stabRow i).countP (fun x => rd stt x == 1 && decide (x < (mkCtx f sec).half))
      = (rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩ ∩ halfSet f).card := by
  have hnd := stabRow_nodup hin i hi
  have hlt := stabRow_lt hin i hi
  have hrs := rowSet_stabRow (f := f) (sec := sec) i hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wt
    rw [supp_indicator, ← hrs, card_rowSet _ hnd hlt]
  · unfold Sector.blockWt
    rw [supp_indicator, countP_eq_card _ _ hnd hlt, ← hrs]
    congr 1
    ext q
    simp only [Finset.mem_filter, mem_rowSet, Finset.mem_inter, decide_eq_true_eq,
      mem_halfSet (sec := sec)]
  · rw [cnt1_eq hI.one _ hnd hlt, hrs]
  · rw [countP_eq_card _ _ hnd hlt, ← hrs]
    congr 1
    ext q
    simp only [Finset.mem_filter, mem_rowSet, Finset.mem_inter, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, mem_halfSet (sec := sec)]
    rw [hI.one q.val]
    tauto

theorem majViol_false (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt) (i : ℕ) : majViol (mkCtx f sec) stt i = true → False := by
  intro h
  by_cases hi : i < (stabs f sec).length
  · obtain ⟨hA, hB, hC, hD⟩ := stab_counts hin hI i hi
    have hg : indicator (rowsS f sec ⟨i, hi⟩) ∈ (sectorOf f sec hin.comm).S :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hu : rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩
        ⊆ supp v ∩ supp (indicator (rowsS f sec ⟨i, hi⟩)) := by
      rw [supp_indicator]
      exact Finset.inter_subset_inter hI.sub (Finset.Subset.refl _)
    obtain ⟨h1, h2⟩ := monotone_majority hT.1 hg hu
    unfold majViol at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [hA, hB, hC, hD] at h
    rcases h with h | ⟨h3, h4⟩
    · omega
    · have := h2 h3
      omega
  · have h0 := stabRow_out f sec i hi
    simp [majViol, h0, cnt1] at h

theorem strictInc_lt : ∀ (l : List ℕ) (a : ℕ), strictInc (a :: l) = true → ∀ x ∈ l, a < x
  | [], _, _, x, hx => by simp at hx
  | b :: l, a, h, x, hx => by
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (strictInc_lt l b h.2 x hx)

theorem strictInc_nodup : ∀ l : List ℕ, strictInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [a], _ => List.nodup_singleton a
  | a :: b :: l, h => by
    have h' := h
    simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h'
    refine List.nodup_cons.2 ⟨fun hmem => ?_, strictInc_nodup (b :: l) h'.2⟩
    exact lt_irrefl _ (strictInc_lt _ _ h a hmem)

theorem oddCount_false (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt) {left : ℕ} (hb : wt v ≤ s.length + left) (odds : List ℕ) :
    oddCount (mkCtx f sec) stt left odds = true → False := by
  intro h
  unfold oddCount at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, mkCtx_rows_size] at h
  obtain ⟨⟨hinc, hall⟩, hlen⟩ := h
  have hnd := strictInc_nodup odds hinc
  have hlt : ∀ c ∈ odds, c < (checks f sec).length := fun c hc => (hall c hc).1
  have hsub : rowSet (checks f sec).length odds
      ⊆ univ.filter (fun i => Odd (rowSet f.n s ∩ rowsC f sec i).card) := by
    intro i hi
    rw [mem_rowSet] at hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (rowOdd_iff hin hI.one i.val i.isLt).1 (hall i.val hi).2
  have h1 := Finset.card_le_card hsub
  rw [card_rowSet odds hnd hlt] at h1
  have h2 := card_odd_checks_le (rowsC f sec) hT.1.1.1 hI.sub (d := (mkCtx f sec).deg)
    (fun q => (hin.degq q).le)
  rw [hI.card] at h2
  have h3 : wt v - s.length ≤ left := by omega
  have h4 := Nat.mul_le_mul_left (mkCtx f sec).deg h3
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlen (h1.trans (h2.trans h4)))

end Leaves

/-! ### E. Witnesses -/

section Witnesses

variable {f : CodeFile} {sec : Sec} {v : Fin f.n → ZMod 2} {s : List ℕ} {stt : St} {W : ℕ}
  {root : List ℕ}

theorem majForbid_zero (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt) (i : ℕ) (q : Fin f.n) (hq : q.val ∉ s) :
    majForbid (mkCtx f sec) stt i q.val = true → v q = 0 := by
  intro h
  by_cases hi : i < (stabs f sec).length
  · obtain ⟨hA, hB, hC, hD⟩ := stab_counts hin hI i hi
    unfold majForbid at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.contains_iff_mem] at h
    rw [hA, hB, hC, hD] at h
    obtain ⟨hqr, hforb⟩ := h
    have hg : indicator (rowsS f sec ⟨i, hi⟩) ∈ (sectorOf f sec hin.comm).S :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hqg : q ∈ supp (indicator (rowsS f sec ⟨i, hi⟩)) := by
      rw [supp_indicator]
      exact (mem_rowsS (i := ⟨i, hi⟩)).2 hqr
    have hqn : q ∉ rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩ :=
      fun hh => hq (mem_rowSet.1 (Finset.mem_inter.1 hh).1)
    have hcard : (insert q (rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩)).card
        = (rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩).card + 1 :=
      Finset.card_insert_of_notMem hqn
    have hcardB : (insert q (rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩) ∩ halfSet f).card
        = (rowSet f.n s ∩ rowsS f sec ⟨i, hi⟩ ∩ halfSet f).card
          + (if q.val < (mkCtx f sec).half then 1 else 0) := by
      by_cases hqh : q.val < (mkCtx f sec).half
      · have hqB : q ∈ halfSet f := (mem_halfSet (sec := sec)).2 hqh
        rw [Finset.insert_inter_of_mem hqB,
          Finset.card_insert_of_notMem (fun hh => hqn (Finset.mem_inter.1 hh).1),
          ite_eq_left hqh]
      · have hqB : q ∉ halfSet f := fun hh => hqh ((mem_halfSet (sec := sec)).1 hh)
        rw [Finset.insert_inter_of_notMem hqB, ite_eq_right hqh, Nat.add_zero]
    refine eq_zero_of_forbidden hT.1 hg hI.sub hqg ?_
    rw [supp_indicator, hcard, hcardB]
    rcases hforb with h1 | ⟨h1, h2⟩
    · left
      exact h1
    · right
      exact ⟨h1, h2⟩
  · have h0 := stabRow_out f sec i hi
    simp [majForbid, h0] at h

theorem chainOK_head (cx : Ctx) (stt : St) : ∀ (l : List ℕ) (x : ℕ),
    chainOK cx stt (x :: l) = true → rd stt x = 1
  | [], x, h => by simpa [chainOK] using h
  | y :: l, x, h => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1

theorem chain_walk (hin : InputOK f sec) (hI : Inv f v s stt) : ∀ (l : List ℕ) (x y : ℕ),
    (x :: l).getLast? = some y → chainOK (mkCtx f sec) stt (x :: l) = true →
    ∃ (hx : x < f.n) (hy : y < f.n)
      (w : (qubitGraph (rowsC f sec) (rowSet f.n s)).Walk ⟨x, hx⟩ ⟨y, hy⟩), w.length = l.length
  | [], x, y, hlast, hch => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    have hxs : x ∈ s := (hI.one x).1 (chainOK_head _ _ [] x hch)
    exact ⟨hI.lt x hxs, hI.lt x hxs, SimpleGraph.Walk.nil, rfl⟩
  | y' :: l, x, y, hlast, hch => by
    rw [List.getLast?_cons_cons] at hlast
    have hxs : x ∈ s := (hI.one x).1 (chainOK_head _ _ _ x hch)
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at hch
    obtain ⟨⟨-, hadj⟩, hrest⟩ := hch
    obtain ⟨hy', hy, w, hw⟩ := chain_walk hin hI l y' y hlast hrest
    have hx : x < f.n := hI.lt x hxs
    have hy's : y' ∈ s := (hI.one y').1 (chainOK_head _ _ l y' hrest)
    unfold adjQ at hadj
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, memRow,
      List.contains_iff_mem] at hadj
    obtain ⟨hne, c, hcx, hcy⟩ := hadj
    obtain ⟨hc, hxc⟩ := (hin.col_iff x hx c).1 hcx
    obtain ⟨-, hyc⟩ := (hin.col_iff y' hy' c).1 hcy
    have hadj' : (qubitGraph (rowsC f sec) (rowSet f.n s)).Adj ⟨x, hx⟩ ⟨y', hy'⟩ :=
      ⟨fun e => hne (Fin.mk.inj e), mem_rowSet.2 hxs, mem_rowSet.2 hy's, ⟨c, hc⟩,
        (mem_rowsC (c := ⟨c, hc⟩)).2 hxc, (mem_rowsC (c := ⟨c, hc⟩)).2 hyc⟩
    exact ⟨hx, hy, SimpleGraph.Walk.cons hadj' w, by
      rw [SimpleGraph.Walk.length_cons, hw, List.length_cons]⟩

theorem cycForbid_zero (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt) (q : Fin f.n) (hq : q.val ∉ s) (a b : ℕ) (path : List ℕ) :
    cycForbid (mkCtx f sec) root.length stt q.val a b path = true → v q = 0 := by
  intro h
  cases path with
  | nil => simp [cycForbid] at h
  | cons x l =>
    obtain ⟨y, hy⟩ : ∃ y, (x :: l).getLast? = some y := by
      cases hl : (x :: l).getLast? with
      | none => simp at hl
      | some y => exact ⟨y, rfl⟩
    unfold cycForbid at h
    rw [List.head?_cons, hy] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, memRow,
      List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨hab, haq⟩, hbq⟩, hax, hby⟩, hch⟩, hlen⟩ := h
    obtain ⟨hx, hyn, w, hw⟩ := chain_walk hin hI l x y hy hch
    have hxs : x ∈ s := (hI.one x).1 (chainOK_head _ _ l x hch)
    obtain ⟨ha, hqa⟩ := (hin.col_iff q.val q.isLt a).1 haq
    obtain ⟨hb, hqb⟩ := (hin.col_iff q.val q.isLt b).1 hbq
    obtain ⟨-, hxa⟩ := (hin.col_iff x hx a).1 hax
    obtain ⟨-, hyb⟩ := (hin.col_iff y hyn b).1 hby
    rw [List.length_cons] at hlen
    have hnot := not_mem_of_makesShortCycle (target_girth hT (by omega)) hI.sub (q := q)
      (fun hh => hq (mem_rowSet.1 hh)) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
      (fun e => hab (Fin.mk.inj e)) ((mem_rowsC (c := ⟨a, ha⟩)).2 hqa)
      ((mem_rowsC (c := ⟨b, hb⟩)).2 hqb) (mem_rowSet.2 hxs)
      ((mem_rowsC (c := ⟨a, ha⟩) (q := ⟨x, hx⟩)).2 hxa)
      ((mem_rowsC (c := ⟨b, hb⟩) (q := ⟨y, hyn⟩)).2 hyb) w (by omega)
    by_contra hv
    exact hnot (mem_supp.2 hv)

theorem witOK_zero (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt) (q : Fin f.n) (hq : q.val ∉ s) (w : Wit) :
    witOK (mkCtx f sec) root.length W stt q.val w = true → v q = 0 := by
  cases w with
  | maj i => exact majForbid_zero hin hT hI i q hq
  | cyc a b path => exact cycForbid_zero hin hT hI q hq a b path

theorem markAll_inv (hin : InputOK f sec) (hT : Target f sec hin.comm W root v) :
    ∀ (l : List (ℕ × Wit)) (stt stt1 : St),
      markAll (mkCtx f sec) root.length W stt l = some stt1 → Inv f v s stt → Inv f v s stt1
  | [], stt, stt1, h, hI => by
    simp only [markAll, Option.some.injEq] at h
    exact h ▸ hI
  | (q, w) :: rest, stt, stt1, h, hI => by
    rw [markAll] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hq, h0⟩, hw⟩ := hc
      have hqs : q ∉ s := by
        intro hh
        have h1 := (hI.one q).2 hh
        rw [h0] at h1
        exact absurd h1 (by decide)
      have hv := witOK_zero hin hT hI ⟨q, hq⟩ hqs w hw
      exact markAll_inv hin hT rest _ stt1 h (hI.wr2 ⟨q, hq⟩ hqs hv)
    · exact absurd h (by simp)

end Witnesses

/-! ### F. Cuts -/

theorem cutStep_some {cx : Ctx} {C C' : St} {cut : List ℕ} (h : cutStep cx C cut = some C') :
    (cut.map (fun c => cnt1 C (cx.row c))).sum % 2 = 1 ∧
    (∀ c ∈ cut, c < cx.rows.size ∧
      ∀ x ∈ cx.row c, rd (updList tog C (cut.flatMap cx.row)) x ≠ 5) ∧
    C' = updList chg (updList tog C (cut.flatMap cx.row)) (cut.flatMap cx.row) := by
  unfold cutStep at h
  have e1 : cut.foldl (fun C c => togList C (cx.row c)) C
      = updList tog C (cut.flatMap cx.row) := foldl_updList tog cx.row cut C
  have e2 : ∀ C1, cut.foldl (fun C c => chgList C (cx.row c)) C1
      = updList chg C1 (cut.flatMap cx.row) := foldl_updList chg cx.row cut
  have e3 : cut.foldl (fun a c => a + cnt1 C (cx.row c)) 0
      = (cut.map (fun c => cnt1 C (cx.row c))).sum := by
    rw [foldl_add_eq]
    simp
  simp only [e1, e2, e3] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at hc
    exact ⟨hc.1, hc.2, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- The invariant of `pack`: `C` agrees with the state on the selected and excluded qubits,
the free qubits are free (0) or charged (3), and the cuts verified so far are packed. -/
structure PackInv (f : CodeFile) (sec : Sec) (s : List ℕ) (stt1 C : St) (t : ℕ) : Prop where
  size : C.size = f.n
  keep : ∀ z, rd stt1 z ≠ 0 → rd C z = rd stt1 z
  free : ∀ z, rd stt1 z = 0 → rd C z = 0 ∨ rd C z = 3
  packed : Packed (kerOf (rowsC f sec)) (rowSet f.n s)
    (univ.filter fun q : Fin f.n => rd stt1 q.val = 2)
    (univ.filter fun q : Fin f.n => rd C q.val = 3) t

section Cuts

variable {f : CodeFile} {sec : Sec} {v : Fin f.n → ZMod 2} {s : List ℕ} {stt1 : St} {W : ℕ}
  {root : List ℕ}

theorem PackInv.init (hI : Inv f v s stt1) : PackInv f sec s stt1 stt1 0 where
  size := hI.size
  keep := fun _ _ => rfl
  free := fun _ hz => Or.inl hz
  packed := (Packed.zero _ _ _).mono (Finset.empty_subset _)

theorem PackInv.one (hI : Inv f v s stt1) {C : St} {t : ℕ} (hP : PackInv f sec s stt1 C t) :
    ∀ y, rd C y = 1 ↔ y ∈ s := by
  intro y
  rw [← hI.one y]
  by_cases hy : rd stt1 y = 0
  · have hC : rd C y ≠ 1 := by
      rcases hP.free y hy with h | h <;> rw [h] <;> decide
    have hS : rd stt1 y ≠ 1 := by
      rw [hy]
      decide
    exact ⟨fun h => absurd h hC, fun h => absurd h hS⟩
  · rw [hP.keep y hy]

theorem cutStep_inv (hin : InputOK f sec) (hI : Inv f v s stt1) {C C' : St} {t : ℕ}
    (cut : List ℕ) (hP : PackInv f sec s stt1 C t)
    (h : cutStep (mkCtx f sec) C cut = some C') : PackInv f sec s stt1 C' (t + 1) := by
  obtain ⟨hpar, hall, rfl⟩ := cutStep_some h
  have hclt : ∀ c ∈ cut, c < (checks f sec).length := by
    intro c hc
    have h1 := (hall c hc).1
    rwa [mkCtx_rows_size] at h1
  generalize hF : cut.flatMap (mkCtx f sec).row = F at hall ⊢
  have hFmem : ∀ x ∈ F, ∃ c ∈ cut, x ∈ (mkCtx f sec).row c := by
    intro x hx
    rw [← hF] at hx
    exact List.mem_flatMap.1 hx
  have hFlt : ∀ x ∈ F, x < f.n := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hFmem x hx
    exact row_lt hin c (hclt c hc) x hxc
  have hF5 : ∀ x ∈ F, rd (updList tog C F) x ≠ 5 := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hFmem x hx
    exact (hall c hc).2 x hxc
  have hrd1 : ∀ z, rd (updList tog C F) z
      = if F.count z % 2 = 1 then tog (rd C z) else rd C z := by
    intro z
    rw [rd_updList tog F C (by rw [hP.size]; exact hFlt) z, iterate_tog]
  have hrd2 : ∀ z, rd (updList chg (updList tog C F) F) z
      = if z ∈ F then chg (rd (updList tog C F) z) else rd (updList tog C F) z := by
    intro z
    rw [rd_updList chg F _ (by rw [size_updList, hP.size]; exact hFlt) z, iterate_chg]
    by_cases hz : z ∈ F
    · have h1 := List.count_pos_iff.2 hz
      rw [ite_eq_right (by omega), ite_eq_left hz]
    · rw [ite_eq_left (List.count_eq_zero_of_not_mem hz), ite_eq_right hz]
  have hnotF : ∀ z, z ∉ F → rd (updList tog C F) z = rd C z := by
    intro z hz
    rw [hrd1, List.count_eq_zero_of_not_mem hz]
    rfl
  have hfree1 : ∀ z, rd stt1 z = 0 → (rd (updList tog C F) z = 0 ∨
      rd (updList tog C F) z = 3 ∨ rd (updList tog C F) z = 4 ∨ rd (updList tog C F) z = 5) := by
    intro z hz
    rw [hrd1]
    rcases hP.free z hz with h | h <;> rw [h] <;> split_ifs <;> decide
  have hfree2 : ∀ z, rd stt1 z = 0 → z ∈ F → rd (updList chg (updList tog C F) F) z = 3 := by
    intro z hz hzF
    rw [hrd2, ite_eq_left hzF]
    rcases hfree1 z hz with h | h | h | h <;> rw [h] <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [size_updList, size_updList, hP.size]
  · intro z hz
    have hCz := hP.keep z hz
    have hfix : tog (rd C z) = rd C z ∧ chg (rd C z) = rd C z := by
      rw [hCz]
      rcases hI.vals z with h0 | h1 | h2
      · exact absurd h0 hz
      · rw [h1]
        decide
      · rw [h2]
        decide
    have e : rd (updList tog C F) z = rd C z := by
      rw [hrd1, hfix.1, ite_self]
    rw [hrd2, e, hfix.2, ite_self, hCz]
  · intro z hz
    by_cases hzF : z ∈ F
    · right
      exact hfree2 z hz hzF
    · rw [hrd2, ite_eq_right hzF, hnotF z hzF]
      exact hP.free z hz
  · refine hP.packed.add (w := lsum f.n F) ?_ ?_ ?_ ?_ ?_
    · rw [← hF]
      exact lsum_isCheck hin cut hclt
    · rw [← hF, sum_lsum _ _ cut (fun c hc => row_nodup hin c (hclt c hc))]
      have e : cut.map (fun c => (rowSet f.n s ∩ rowSet f.n ((mkCtx f sec).row c)).card)
          = cut.map (fun c => cnt1 C ((mkCtx f sec).row c)) :=
        List.map_congr_left (fun c hc =>
          (cnt1_eq (hP.one hI) _ (row_nodup hin c (hclt c hc)) (row_lt hin c (hclt c hc))).symm)
      rw [e]
      exact ZMod.natCast_eq_one_iff_odd.2 (Nat.odd_iff.2 hpar)
    · intro z hz _ _
      have hz3 : rd C z.val = 3 := (Finset.mem_filter.1 hz).2
      by_contra hne
      have h5 := hF5 z.val (mem_of_lsum_ne_zero hne)
      rw [hrd1, ite_eq_left (lsum_ne_zero.1 hne), hz3] at h5
      exact h5 (by decide)
    · intro z hz
      have hz3 : rd C z.val = 3 := (Finset.mem_filter.1 hz).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hzF : z.val ∈ F
      · rw [hrd2, ite_eq_left hzF, hrd1, hz3]
        split_ifs <;> decide
      · rw [hrd2, ite_eq_right hzF, hnotF _ hzF, hz3]
    · intro q hqP hqE hne
      have h0 : rd stt1 q.val = 0 := by
        rcases hI.vals q.val with h | h | h
        · exact h
        · exact absurd (mem_rowSet.2 ((hI.one q.val).1 h)) hqP
        · have hm : q ∈ (univ.filter fun q : Fin f.n => rd stt1 q.val = 2) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          exact absurd hm hqE
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfree2 q.val h0 (mem_of_lsum_ne_zero hne)⟩

theorem pack_inv (hin : InputOK f sec) (hI : Inv f v s stt1) :
    ∀ (cuts : List (List ℕ)) (C : St) (t t' : ℕ) (C' : St), PackInv f sec s stt1 C t →
      pack (mkCtx f sec) C t cuts = some (t', C') → PackInv f sec s stt1 C' t'
  | [], C, t, t', C', hP, h => by
    simp only [pack, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hP
  | cut :: rest, C, t, t', C', hP, h => by
    rw [pack] at h
    split at h
    · exact absurd h (by simp)
    · rename_i C1 hC1
      exact pack_inv hin hI rest C1 (t + 1) t' C' (cutStep_inv hin hI cut hP hC1) h

theorem PackInv.le (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt1) {C : St} {t : ℕ} (hP : PackInv f sec s stt1 C t) :
    s.length + t ≤ wt v := by
  have h := hP.packed.card_le hT.1.1.1 hI.sub
    (fun q hq => hI.two q (Finset.mem_filter.1 hq).2)
  rwa [hI.card] at h

theorem budgetCut_false (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt1) {C : St} {t : ℕ} (hP : PackInv f sec s stt1 C t) {left : ℕ}
    (hb : wt v ≤ s.length + left) (x : Fin f.n) (hxs : x.val ∉ s) (hxv : v x ≠ 0) :
    budgetCut (mkCtx f sec) stt1 C t left x.val = false := by
  by_contra hne
  have h : budgetCut (mkCtx f sec) stt1 C t left x.val = true := by
    cases hb' : budgetCut (mkCtx f sec) stt1 C t left x.val with
    | true => rfl
    | false => exact absurd hb' hne
  unfold budgetCut at h
  simp only [decide_eq_true_eq] at h
  have hcol : ∀ c ∈ (mkCtx f sec).colOf x.val, c < (checks f sec).length :=
    fun c hc => ((hin.col_iff x.val x.isLt c).1 hc).1
  rw [countP_eq_card _ _ (hin.col_nodup x.val x.isLt) hcol] at h
  have hmain := child_budget_rows hin.squareFree hP.packed hT.1.1.1 hI.sub
    (fun q hq => hI.two q (Finset.mem_filter.1 hq).2) (q := x)
    (fun hh => hxs (mem_rowSet.1 hh)) hxv
    ((rowSet (checks f sec).length ((mkCtx f sec).colOf x.val)).filter (fun q =>
      (!rowOdd (mkCtx f sec) stt1 q.val &&
        ((mkCtx f sec).row q.val).all (fun z => rd C z != 3 || z == x.val)) = true))
    (by
      intro j hj
      have h1 := mem_rowSet.1 (Finset.mem_filter.1 hj).1
      exact (mem_rowsC (c := j)).2 ((hin.col_iff x.val x.isLt j.val).1 h1).2)
    (by
      intro j hj
      have h1 := (Finset.mem_filter.1 hj).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      rw [← Nat.not_odd_iff_even]
      intro hodd
      have h2 := (rowOdd_iff hin hI.one j.val j.isLt).2 hodd
      rw [h1.1] at h2
      exact absurd h2 (by decide))
    (by
      intro j hj z hzj hzCh
      have h1 := (Finset.mem_filter.1 hj).2
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq] at h1
      have hz3 : rd C z.val = 3 := (Finset.mem_filter.1 hzCh).2
      rcases h1.2 z.val ((mem_rowsC (c := j)).1 hzj) with h2 | h2
      · exact absurd hz3 h2
      · exact Fin.ext h2)
  rw [hI.card] at hmain
  have hch : (if x ∈ (univ.filter fun q : Fin f.n => rd C q.val = 3) then 1 else 0)
      = (if (rd C x.val == 3) = true then 1 else 0) := by
    by_cases h3 : rd C x.val = 3
    · have hm : x ∈ (univ.filter fun q : Fin f.n => rd C q.val = 3) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩
      rw [ite_eq_left hm, ite_eq_left (beq_iff_eq.2 h3)]
    · have hm : x ∉ (univ.filter fun q : Fin f.n => rd C q.val = 3) :=
        fun hh => h3 (Finset.mem_filter.1 hh).2
      rw [ite_eq_right hm, ite_eq_right (fun hh => h3 (beq_iff_eq.1 hh))]
  rw [hch] at hmain
  omega

end Cuts

/-! ### F2. The label test

`labelPrune` computes with natural numbers under XOR.  `XNat` is that monoid (every element is its
own negative), so that the signatures `sigOf` are the signatures `Code07.sig` of the labels
`lamOf`, and `Code07.labelTest_target` applies. -/

/-- The natural numbers with XOR as addition: the values of the labels. -/
structure XNat where
  val : ℕ

namespace XNat

instance : Add XNat := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩

instance : Zero XNat := ⟨⟨0⟩⟩

instance : AddCommMonoid XNat where
  add_assoc a b c := congrArg XNat.mk (Nat.xor_assoc a.val b.val c.val)
  zero_add a := congrArg XNat.mk (Nat.zero_xor a.val)
  add_zero a := congrArg XNat.mk (Nat.xor_zero a.val)
  add_comm a b := congrArg XNat.mk (Nat.xor_comm a.val b.val)
  nsmul := nsmulRec

theorem add_self (x : XNat) : x + x = 0 := congrArg XNat.mk (Nat.xor_self x.val)

/-- A fold with XOR is a sum in `XNat`. -/
theorem foldl_xor (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    (⟨l.foldl (fun a r => a ^^^ g r) a⟩ : XNat) = ⟨a⟩ + (l.map (fun r => (⟨g r⟩ : XNat))).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_xor g l, List.map_cons, List.sum_cons, ← add_assoc]
    rfl

/-- A fold that adds (XOR) the values at the entries satisfying `p`. -/
theorem foldl_ite (p : ℕ → Bool) (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    (⟨l.foldl (fun a q => if p q = true then a ^^^ g q else a) a⟩ : XNat)
      = ⟨a⟩ + ((l.filter p).map (fun r => (⟨g r⟩ : XNat))).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons]
    by_cases h : p x = true
    · rw [ite_eq_left h, foldl_ite p g l, List.filter_cons_of_pos h, List.map_cons, List.sum_cons,
        ← add_assoc]
      rfl
    · rw [ite_eq_right h, foldl_ite p g l, List.filter_cons_of_neg h]

end XNat

/-- The residual of the label test: XOR of the signatures of the selected qubits. -/
def labelT (cx : Ctx) (stt : St) (lam : Array ℕ) : ℕ :=
  (List.range cx.n).foldl (fun a q => if rd stt q == 1 then a ^^^ sigOf cx lam q else a) 0

/-- The nonzero signatures of the free qubits. -/
def labelSigs (cx : Ctx) (stt : St) (lam : Array ℕ) : List ℕ :=
  (((List.range cx.n).filter (fun q => rd stt q == 0)).map (sigOf cx lam)).filter (fun s => s != 0)

/-- The table of `labelPrune`: the signatures by residue modulo 4093. -/
def labelTbl (sigs : List ℕ) : Array (List ℕ) :=
  sigs.foldl (fun (m : Array (List ℕ)) s => m.modify (s % 4093) (fun l => s :: l))
    (Array.replicate 4093 [])

/-- `labelPrune` with its local definitions named. -/
theorem labelPrune_eq (cx : Ctx) (stt C : St) (e : ℕ) (lam : Array ℕ) :
    labelPrune cx stt C e lam =
      (!lam.isEmpty && decide (e ≤ 2) &&
        (List.range cx.n).all (fun q => rd C q != 3 || sigOf cx lam q == 0) &&
        (labelT cx stt lam != 0 &&
          (e == 0 ||
            (!((labelTbl (labelSigs cx stt lam)).getD (labelT cx stt lam % 4093) []).contains
                (labelT cx stt lam) &&
              (e == 1 || (labelSigs cx stt lam).all (fun s =>
                !((labelTbl (labelSigs cx stt lam)).getD ((s ^^^ labelT cx stt lam) % 4093)
                  []).contains (s ^^^ labelT cx stt lam))))))) := rfl

theorem getD_modify_cons (m : Array (List ℕ)) (i j y : ℕ) (hj : j < m.size) :
    (m.modify i (fun l => y :: l)).getD j []
      = if i = j then y :: m.getD j [] else m.getD j [] := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    Array.getElem?_eq_getElem hj]
  split_ifs <;> rfl

/-- The table finds every entry of the list (and keeps what it contained). -/
theorem tbl_contains : ∀ (l : List ℕ) (m : Array (List ℕ)), m.size = 4093 → ∀ x : ℕ,
    (x ∈ l ∨ (m.getD (x % 4093) []).contains x = true) →
    ((l.foldl (fun (m : Array (List ℕ)) s => m.modify (s % 4093) (fun l => s :: l)) m).getD
      (x % 4093) []).contains x = true
  | [], m, _, x, h => by
    rcases h with h | h
    · simp at h
    · exact h
  | y :: l, m, hm, x, h => by
    rw [List.foldl_cons]
    refine tbl_contains l _ (by rw [Array.size_modify, hm]) x ?_
    have hx : x % 4093 < m.size := by
      rw [hm]
      exact Nat.mod_lt _ (by decide)
    rw [getD_modify_cons m _ _ y hx]
    rcases h with h | h
    · rcases List.mem_cons.1 h with h | h
      · right
        subst h
        rw [ite_eq_left rfl]
        exact List.contains_iff_mem.2 List.mem_cons_self
      · left
        exact h
    · right
      by_cases hyx : y % 4093 = x % 4093
      · rw [ite_eq_left hyx]
        exact List.contains_iff_mem.2 (List.mem_cons_of_mem _ (List.contains_iff_mem.1 h))
      · rw [ite_eq_right hyx]
        exact h

theorem labelTbl_contains (sigs : List ℕ) (x : ℕ) (hx : x ∈ sigs) :
    ((labelTbl sigs).getD (x % 4093) []).contains x = true :=
  tbl_contains sigs _ Array.size_replicate x (Or.inl hx)

theorem mem_labelSigs {cx : Ctx} {stt : St} {lam : Array ℕ} {q : ℕ} (hq : q < cx.n)
    (h0 : rd stt q = 0) (hne : sigOf cx lam q ≠ 0) : sigOf cx lam q ∈ labelSigs cx stt lam :=
  List.mem_filter.2 ⟨List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 hq, beq_iff_eq.2 h0⟩,
    rfl⟩, bne_iff_ne.2 hne⟩

/-- What `labelPrune` tests, in terms of the signatures `sigOf` and the residual `labelT`: the
outside budget is at most 2, the charged qubits have signature 0, the residual is not 0, it is not
the signature of a free qubit (if `e ≠ 0`), nor the XOR of two nonzero signatures of free qubits
(if `e = 2`). -/
theorem labelPrune_spec {cx : Ctx} {stt C : St} {e : ℕ} {lam : Array ℕ}
    (h : labelPrune cx stt C e lam = true) :
    e ≤ 2 ∧ (∀ q, q < cx.n → rd C q = 3 → sigOf cx lam q = 0) ∧ labelT cx stt lam ≠ 0 ∧
    (e ≠ 0 → ∀ q, q < cx.n → rd stt q = 0 → sigOf cx lam q ≠ labelT cx stt lam) ∧
    (e = 2 → ∀ q q', q < cx.n → q' < cx.n → rd stt q = 0 → rd stt q' = 0 →
      sigOf cx lam q ≠ 0 → sigOf cx lam q' ≠ 0 →
      sigOf cx lam q ^^^ sigOf cx lam q' ≠ labelT cx stt lam) := by
  rw [labelPrune_eq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨-, he⟩, hall⟩, hT0, hrest⟩ := h
  refine ⟨he, ?_, hT0, ?_, ?_⟩
  · intro q hq h3
    rcases hall q hq with h | h
    · exact absurd h3 h
    · exact h
  · intro he0 q hq h0 hEq
    rcases hrest with h | ⟨h1, -⟩
    · exact he0 h
    · have h2 := labelTbl_contains _ _ (mem_labelSigs (lam := lam) hq h0 (by rw [hEq]; exact hT0))
      rw [hEq, h1] at h2
      exact Bool.false_ne_true h2
  · intro he2 q q' hq hq' h0 h0' hne hne' hEq
    rcases hrest with h | ⟨-, h | h⟩
    · omega
    · omega
    · have hb : sigOf cx lam q ^^^ labelT cx stt lam = sigOf cx lam q' := by
        rw [← hEq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have h3 := h _ (mem_labelSigs (lam := lam) hq h0 hne)
      rw [hb] at h3
      have h4 := labelTbl_contains _ _ (mem_labelSigs (lam := lam) hq' h0' hne')
      rw [h3] at h4
      exact Bool.false_ne_true h4

section Labels

variable {f : CodeFile} {sec : Sec} {v : Fin f.n → ZMod 2} {s : List ℕ} {stt1 : St} {W : ℕ}
  {root : List ℕ}

/-- The labels proposed by the oracle, as a function on the checks with values in `XNat`. -/
def lamOf (f : CodeFile) (sec : Sec) (lam : Array ℕ) : Fin (checks f sec).length → XNat :=
  fun i => ⟨lam.getD i.val 0⟩

/-- `sigOf` is the signature of the rule lemmas. -/
theorem sig_eq (hin : InputOK f sec) (lam : Array ℕ) (q : Fin f.n) :
    Code07.sig (rowsC f sec) (lamOf f sec lam) q = ⟨sigOf (mkCtx f sec) lam q.val⟩ := by
  have hset : (univ.filter fun r => q ∈ rowsC f sec r)
      = rowSet (checks f sec).length ((mkCtx f sec).colOf q.val) := by
    ext r
    rw [Finset.mem_filter, mem_rowSet, hin.col_iff q.val q.isLt, mem_rowsC]
    exact ⟨fun h => ⟨r.isLt, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩
  have h1 := sum_rowSet (N := (checks f sec).length) (fun r => (⟨lam.getD r 0⟩ : XNat)) _
    (hin.col_nodup q.val q.isLt) (fun c hc => ((hin.col_iff q.val q.isLt c).1 hc).1)
  have h2 := XNat.foldl_xor (fun r => lam.getD r 0) ((mkCtx f sec).colOf q.val) 0
  unfold Code07.sig
  rw [hset]
  exact h1.trans ((zero_add _).symm.trans h2.symm)

/-- The residual `labelT` is the sum of the signatures of the selected qubits. -/
theorem sum_sig_eq (hin : InputOK f sec) (hI : Inv f v s stt1) (lam : Array ℕ) :
    ∑ q ∈ rowSet f.n s, Code07.sig (rowsC f sec) (lamOf f sec lam) q
      = ⟨labelT (mkCtx f sec) stt1 lam⟩ := by
  have hset : rowSet f.n s = rowSet f.n ((List.range f.n).filter (fun q => rd stt1 q == 1)) := by
    ext q
    rw [mem_rowSet, mem_rowSet, List.mem_filter, List.mem_range, beq_iff_eq, hI.one]
    exact ⟨fun h => ⟨q.isLt, h⟩, fun h => h.2⟩
  have h1 := sum_rowSet (N := f.n) (fun q => (⟨sigOf (mkCtx f sec) lam q⟩ : XNat)) _
    (List.nodup_range.filter (fun q => rd stt1 q == 1))
    (fun x hx => List.mem_range.1 (List.mem_filter.1 hx).1)
  have h2 := XNat.foldl_ite (fun q => rd stt1 q == 1) (sigOf (mkCtx f sec) lam) (List.range f.n) 0
  rw [hset, Finset.sum_congr rfl (fun q _ => sig_eq hin lam q)]
  exact h1.trans ((zero_add _).symm.trans h2.symm)

/-- **The label test never closes a node on the way to the operator followed.**  At a node whose
state `stt1` satisfies `Inv`, with packed cuts `(t, C)` and `t ≤ left' + 1`, the test
`labelPrune` at outside budget `left' + 1 - t` cannot return `true` (`Code07.labelTest_target`,
with the cuts of `Packed`, the free qubits as unbanned set and the charged qubits as `D`). -/
theorem labelPrune_false (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (hI : Inv f v s stt1) {C : St} {t : ℕ} (hP : PackInv f sec s stt1 C t) {left' : ℕ}
    (hb : wt v ≤ s.length + (left' + 1)) (ht : t ≤ left' + 1) (lam : Array ℕ) :
    labelPrune (mkCtx f sec) stt1 C (left' + 1 - t) lam = true → False := by
  intro h
  obtain ⟨he, hD, hT0, h1, h2⟩ := labelPrune_spec h
  obtain ⟨κ, inst, r, Dk, hcard, hr, hodd, hdisj, hcov, hsub⟩ := hP.packed
  -- a free qubit is neither selected nor excluded
  have hfree : ∀ q : Fin f.n, q ∈ (univ.filter fun q : Fin f.n => rd stt1 q.val = 0) →
      q ∉ rowSet f.n s ∧ q ∉ (univ.filter fun q : Fin f.n => rd stt1 q.val = 2) := by
    intro q hq
    have h0 : rd stt1 q.val = 0 := (Finset.mem_filter.1 hq).2
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · have h3 := (hI.one q.val).2 (mem_rowSet.1 hh)
      rw [h0] at h3
      exact absurd h3 (by decide)
    · have h3 := (Finset.mem_filter.1 hh).2
      rw [h0] at h3
      exact absurd h3 (by decide)
  have key := Code07.labelTest_target (row := rowsC f sec) XNat.add_self hT.1.1.1
    (P := rowSet f.n s) (U := univ.filter fun q : Fin f.n => rd stt1 q.val = 0)
    (D := univ.filter fun q : Fin f.n => rd C q.val = 3) hI.sub
    (by
      intro q hqv hqP
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hI.vals q.val with h0 | h1 | h2
      · exact h0
      · exact absurd (mem_rowSet.2 ((hI.one q.val).1 h1)) hqP
      · exact absurd (hI.two q h2) hqv)
    r (fun i => ⟨hr i, hodd i⟩)
    (by
      intro i j hij q hq hne
      by_contra hne'
      obtain ⟨hqP, hqE⟩ := hfree q hq
      exact Finset.disjoint_left.1 (hdisj i j hij) (hcov i q hqP hqE hne)
        (hcov j q hqP hqE hne'))
    (by
      intro i q hq hne
      obtain ⟨hqP, hqE⟩ := hfree q hq
      exact hsub i (hcov i q hqP hqE hne))
    (lamOf f sec lam)
    (by
      intro q hq
      rw [sig_eq hin lam q, hD q.val q.isLt (Finset.mem_filter.1 hq).2]
      rfl)
    (W := wt v) (e := left' + 1 - t) le_rfl
    (by rw [hI.card, hcard]; omega) he
  rw [← Code07.sum_sig (rowsC f sec) XNat.add_self (lamOf f sec lam) (rowSet f.n s),
    sum_sig_eq hin hI lam] at key
  unfold Code07.FewExtraPossible at key
  rcases key with h0 | ⟨he0, ⟨q, hq, hEq⟩ | ⟨he2, q, hq, q', hq', hne, hne', hEq⟩⟩
  · exact hT0 (congrArg XNat.val h0)
  · rw [sig_eq hin lam q] at hEq
    exact h1 he0 q.val q.isLt (Finset.mem_filter.1 hq).2 (congrArg XNat.val hEq)
  · rw [sig_eq hin lam q, sig_eq hin lam q'] at hEq
    rw [sig_eq hin lam q] at hne
    rw [sig_eq hin lam q'] at hne'
    exact h2 he2 q.val q'.val q.isLt q'.isLt (Finset.mem_filter.1 hq).2
      (Finset.mem_filter.1 hq').2 (fun h => hne (congrArg XNat.mk h))
      (fun h => hne' (congrArg XNat.mk h)) (congrArg XNat.val hEq)

end Labels

/-! ### G. Branching -/

theorem first_split (p : ℕ → Prop) : ∀ (l : List ℕ), (∃ x ∈ l, p x) →
    ∃ before x after, l = before ++ x :: after ∧ p x ∧ ∀ y ∈ before, ¬ p y
  | [], h => by
    obtain ⟨x, hx, _⟩ := h
    simp at hx
  | a :: l, h => by
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx ha
      · obtain ⟨b, x', af, e, hp, hb⟩ := first_split p l ⟨x, hx, hpx⟩
        refine ⟨a :: b, x', af, by rw [e]; rfl, hp, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact hb y hy

theorem loopC_cons_true {U : Type} (child : ℕ → St → U → Bool × U × List Sub) (x : ℕ)
    (rest : List ℕ) (stt : St) (u : U) (h : (child x (wr stt x 1) u).1 = true) :
    loopC child (x :: rest) stt u =
      ((loopC child rest (wr stt x 2) (child x (wr stt x 1) u).2.1).1,
        (loopC child rest (wr stt x 2) (child x (wr stt x 1) u).2.1).2.1,
        (child x (wr stt x 1) u).2.2
          ++ (loopC child rest (wr stt x 2) (child x (wr stt x 1) u).2.1).2.2) := by
  rw [loopC]
  simp only [h, ite_true]

theorem loopC_cons_false {U : Type} (child : ℕ → St → U → Bool × U × List Sub) (x : ℕ)
    (rest : List ℕ) (stt : St) (u : U) (h : ¬ (child x (wr stt x 1) u).1 = true) :
    (loopC child (x :: rest) stt u).1 = false := by
  rw [loopC]
  simp only [h]
  rfl

theorem loopC_split {U : Type} (child : ℕ → St → U → Bool × U × List Sub) :
    ∀ (before : List ℕ) (x : ℕ) (after : List ℕ) (stt : St) (u : U),
      (loopC child (before ++ x :: after) stt u).1 = true →
      ∃ u', (child x (wr (before.foldl (fun a y => wr a y 2) stt) x 1) u').1 = true ∧
        ∀ sub ∈ (child x (wr (before.foldl (fun a y => wr a y 2) stt) x 1) u').2.2,
          sub ∈ (loopC child (before ++ x :: after) stt u).2.2
  | [], x, after, stt, u, h => by
    by_cases hr : (child x (wr stt x 1) u).1 = true
    · rw [List.nil_append, loopC_cons_true child x after stt u hr]
      exact ⟨u, hr, fun sub hsub => List.mem_append_left _ hsub⟩
    · rw [List.nil_append, loopC_cons_false child x after stt u hr] at h
      exact absurd h (by decide)
  | b :: before, x, after, stt, u, h => by
    by_cases hr : (child b (wr stt b 1) u).1 = true
    · rw [List.cons_append, loopC_cons_true child b _ stt u hr] at h ⊢
      obtain ⟨u', h1, h2⟩ := loopC_split child before x after (wr stt b 2) _ h
      exact ⟨u', h1, fun sub hsub => List.mem_append_right _ (h2 sub hsub)⟩
    · rw [List.cons_append, loopC_cons_false child b _ stt u hr] at h
      exact absurd h (by decide)

theorem mem_ordered (row list : List ℕ) (x : ℕ) :
    x ∈ list.filter (fun x => row.contains x) ++ row.filter (fun x => !list.contains x)
      ↔ x ∈ row := by
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq]
  by_cases h : x ∈ list <;> simp [h]

theorem loopC_first {U : Type} (child : ℕ → St → U → Bool × U × List Sub) (p : ℕ → Prop)
    (cands : List ℕ) (stt : St) (u : U) (h : (loopC child cands stt u).1 = true)
    (hex : ∃ x ∈ cands, p x) :
    ∃ (before : List ℕ) (x : ℕ) (u' : U), (∀ y ∈ before, y ∈ cands ∧ ¬ p y) ∧ x ∈ cands ∧ p x ∧
      (child x (wr (before.foldl (fun a y => wr a y 2) stt) x 1) u').1 = true ∧
      ∀ sub ∈ (child x (wr (before.foldl (fun a y => wr a y 2) stt) x 1) u').2.2,
        sub ∈ (loopC child cands stt u).2.2 := by
  obtain ⟨before, x, after, hsplit, hpx, hbefore⟩ := first_split p cands hex
  subst hsplit
  obtain ⟨u', h1, h2⟩ := loopC_split child before x after stt u h
  exact ⟨before, x, u', fun y hy => ⟨List.mem_append_left _ hy, hbefore y hy⟩,
    List.mem_append_right _ List.mem_cons_self, hpx, h1, h2⟩

/-! ### H. The growth phase -/

section Growth

variable {U : Type} {f : CodeFile} {sec : Sec} {v : Fin f.n → ZMod 2} {W : ℕ} {root : List ℕ}

theorem odd_pivot (hin : InputOK f sec) (hT : Target f sec hin.comm W root v) {s : List ℕ}
    {stt1 : St} (hI : Inv f v s stt1) (c : ℕ) (hc : c < (checks f sec).length)
    (hodd : rowOdd (mkCtx f sec) stt1 c = true) :
    ∃ q : Fin f.n, q.val ∉ s ∧ q.val ∈ (mkCtx f sec).row c ∧ v q ≠ 0 := by
  have h1 := (rowOdd_iff hin hI.one c hc).1 hodd
  have h2 : ∑ q ∈ rowSet f.n s, indicator (rowsC f sec ⟨c, hc⟩) q = 1 := by
    rw [sum_indicator]
    exact ZMod.natCast_eq_one_iff_odd.2 h1
  obtain ⟨q, hqP, hqr, hqv⟩ := exists_new_qubit_of_odd_check hT.1.1.1
    (isCheck_indicator_kerOf (rowsC f sec) ⟨c, hc⟩) hI.sub h2
  exact ⟨q, fun hh => hqP (mem_rowSet.2 hh),
    (mem_rowsC (c := ⟨c, hc⟩)).1 (indicator_ne_zero.1 hqr), hqv⟩

/-- The last case in the definition of `grow`: the branching over the free qubits of the pivot
row (those of `list` first) that the child-budget rule does not discard.  `stt1` is the state
after `markAll`, and `(t, C)` the result of `pack`. -/
def branch (orc : Oracle U) (cx : Ctx) (g W : ℕ) (z0 : St) (E : Option ℕ) (left' : ℕ)
    (s : List ℕ) (stt1 C : St) (t pivot : ℕ) (list : List ℕ) (u : U) : Bool × U × List Sub :=
  loopC (fun x stt' u =>
      let r := grow orc cx g W z0 (E.map (fun e => e - 1)) left' (x :: s) stt' (orc.push u x)
      (r.1, orc.pop r.2.1, r.2.2))
    ((list.filter (fun x => (cx.row pivot).contains x) ++
        (cx.row pivot).filter (fun x => !list.contains x)).filter (fun x =>
      rd stt1 x == 0 && !(cx.budget && budgetCut cx stt1 C t (left' + 1) x)))
    stt1 u

/-- The branching step.  At a node whose state `stt1` satisfies `Inv`, with packed cuts `(t, C)`,
an odd pivot and a positive budget `left' + 1`: if the branching returns `true`, the operator `v`
extends one of the children, whose open nodes are among those of the branching.  Nothing here
depends on the tests that `grow` makes before it branches. -/
theorem grow_branch (orc : Oracle U) (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (E : Option ℕ) (left' : ℕ) (s : List ℕ) (stt1 C : St) (t pivot : ℕ) (list : List ℕ) (u : U)
    (hI1 : Inv f v s stt1) (hP : PackInv f sec s stt1 C t)
    (hb : wt v ≤ s.length + (left' + 1))
    (hpl : pivot < (checks f sec).length) (hodd : rowOdd (mkCtx f sec) stt1 pivot = true)
    (h : (branch orc (mkCtx f sec) root.length W (zeros f.n) E left' s stt1 C t pivot list
      u).1 = true) :
    ∃ (x : ℕ) (stt' : St) (u' : U), Inv f v (x :: s) stt' ∧
      (grow orc (mkCtx f sec) root.length W (zeros f.n) (E.map (fun e => e - 1)) left' (x :: s)
        stt' u').1 = true ∧
      ∀ sub ∈ (grow orc (mkCtx f sec) root.length W (zeros f.n) (E.map (fun e => e - 1)) left'
          (x :: s) stt' u').2.2,
        sub ∈ (branch orc (mkCtx f sec) root.length W (zeros f.n) E left' s stt1 C t pivot list
          u).2.2 := by
  obtain ⟨q, hqs, hqrow, hqv⟩ := odd_pivot hin hT hI1 pivot hpl hodd
  have hq0 : rd stt1 q.val = 0 := by
    rcases hI1.vals q.val with h0 | h1 | h2
    · exact h0
    · exact absurd ((hI1.one q.val).1 h1) hqs
    · exact absurd (hI1.two q h2) hqv
  have hbud := budgetCut_false hin hT hI1 hP hb q hqs hqv
  unfold branch at h ⊢
  obtain ⟨before, x, u', hbefore, hxc, ⟨hx, hxv⟩, hchild, hsub⟩ :=
    loopC_first _ (fun x => ∃ hx : x < f.n, v ⟨x, hx⟩ ≠ 0) _ _ _ h
      ⟨q.val, List.mem_filter.2 ⟨(mem_ordered _ _ _).2 hqrow, by simp [hq0, hbud]⟩,
        q.isLt, hqv⟩
  have hfree : ∀ y, y ∈ List.filter
      (fun x => rd stt1 x == 0 &&
        !((mkCtx f sec).budget && budgetCut (mkCtx f sec) stt1 C t (left' + 1) x))
      (List.filter (fun x => ((mkCtx f sec).row pivot).contains x) list ++
        List.filter (fun x => !list.contains x) ((mkCtx f sec).row pivot)) →
      y < f.n ∧ y ∉ s := by
    intro y hy
    obtain ⟨hyo, hycond⟩ := List.mem_filter.1 hy
    have hyrow := (mem_ordered _ _ _).1 hyo
    simp only [Bool.and_eq_true, beq_iff_eq] at hycond
    refine ⟨row_lt hin _ hpl y hyrow, fun hys => ?_⟩
    have h1 := (hI1.one y).2 hys
    rw [hycond.1] at h1
    exact absurd h1 (by decide)
  have hbefore' : ∀ y ∈ before, ∃ hy : y < f.n, y ∉ s ∧ v ⟨y, hy⟩ = 0 := by
    intro y hy
    obtain ⟨hyc, hnp⟩ := hbefore y hy
    obtain ⟨hylt, hys⟩ := hfree y hyc
    refine ⟨hylt, hys, ?_⟩
    by_contra hv
    exact hnp ⟨hylt, hv⟩
  have hI2 := (hI1.fold2 before stt1 hbefore').wr1 ⟨x, hx⟩ (hfree x hxc).2 hxv
  exact ⟨x, _, orc.push u' x, hI2, hchild, hsub⟩

/-- One node of the growth phase: either it is returned as an open node, or the operator `v`
extends one of its children, whose open nodes are among those of the node.

The proof follows the definition of `grow` test by test (one `split at hres` per `if` / `match`,
in the order of the definition); a test that returns `true` is refuted with the facts collected
up to that point, and the last case is `grow_branch`. -/
theorem grow_node (orc : Oracle U) (hin : InputOK f sec) (hT : Target f sec hin.comm W root v)
    (E : Option ℕ) (left : ℕ) (s : List ℕ) (stt : St) (u : U)
    (h : (grow orc (mkCtx f sec) root.length W (zeros f.n) E left s stt u).1 = true)
    (hI : Inv f v s stt) (hb : wt v ≤ s.length + left) :
    (E = some 0 ∧ (grow orc (mkCtx f sec) root.length W (zeros f.n) E left s stt u).2.2
        = [{ left := left, s := s, stt := stt }]) ∨
    ∃ (left' x : ℕ) (stt' : St) (u' : U), left = left' + 1 ∧ Inv f v (x :: s) stt' ∧
      (grow orc (mkCtx f sec) root.length W (zeros f.n) (E.map (fun e => e - 1)) left' (x :: s)
        stt' u').1 = true ∧
      ∀ sub ∈ (grow orc (mkCtx f sec) root.length W (zeros f.n) (E.map (fun e => e - 1)) left'
          (x :: s) stt' u').2.2,
        sub ∈ (grow orc (mkCtx f sec) root.length W (zeros f.n) E left s stt u).2.2 := by
  generalize hres : grow orc (mkCtx f sec) root.length W (zeros f.n) E left s stt u = res at h ⊢
  rw [grow.eq_1] at hres
  -- `E = some 0`: the node is returned as an open node
  split at hres
  · rename_i hE
    left
    subst hres
    exact ⟨beq_iff_eq.1 hE, rfl⟩
  right
  dsimp only at hres
  generalize orc.plan u stt left = pu at hres
  -- `plan.kind = 0`: the leaf `closedOK`
  split at hres
  · subst hres
    exact (closedOK_false hin hT hI _ h).elim
  -- `plan.kind = 1`: the leaf `majViol`
  split at hres
  · subst hres
    exact (majViol_false hin hT hI _ h).elim
  -- `plan.kind = 2`: the leaf `oddCount`
  split at hres
  · subst hres
    exact (oddCount_false hin hT hI hb _ h).elim
  -- `plan.kind = 4`: the oracle gave up
  split at hres
  · subst hres
    exact (Bool.false_ne_true h).elim
  -- `markAll`: the witnesses are verified, giving the state `stt1`
  split at hres
  · subst hres
    exact (Bool.false_ne_true h).elim
  rename_i stt1 hmark
  have hI1 : Inv f v s stt1 := markAll_inv hin hT _ stt stt1 hmark hI
  -- the pivot is an odd check
  split at hres
  · subst hres
    exact (Bool.false_ne_true h).elim
  rename_i hpiv
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq]
    at hpiv
  rw [mkCtx_rows_size] at hpiv
  -- `left = 0`: an odd check needs one more qubit
  split at hres
  · obtain ⟨q, hqs, -, hqv⟩ := odd_pivot hin hT hI1 _ hpiv.1 hpiv.2
    have hsucc := hI1.succ_le q hqs hqv
    omega
  rename_i left'
  -- `pack`: the cuts are verified, giving their number `t` and the charges `C`
  split at hres
  · subst hres
    exact (Bool.false_ne_true h).elim
  rename_i t C hpack
  have hP : PackInv f sec s stt1 C t :=
    pack_inv hin hI1 _ stt1 0 t C (PackInv.init hI1) hpack
  have hPle : s.length + t ≤ wt v := hP.le hin hT hI1
  -- `left' + 1 < t`: more packed cuts than qubits left
  split at hres
  · omega
  rename_i hnlt
  have ht : t ≤ left' + 1 := Nat.le_of_not_lt hnlt
  -- the label test
  split at hres
  · rename_i hlab
    exact (labelPrune_false hin hT hI1 hP hb ht _ hlab).elim
  /- A further prune `if … then (true, u, [])` of `grow` is handled here by one more
       split at hres
       · rename_i htest
         exact (… hI1 hP hb … htest).elim
     with the facts at hand:
       `hI1  : Inv f v s stt1`                     (state after `markAll`)
       `hP   : PackInv f sec s stt1 C t`           (`hP.packed : Packed …` for the cuts `(t, C)`)
       `hb   : wt v ≤ s.length + (left' + 1)`      (the budget)
       `hPle : s.length + t ≤ wt v`,  `ht : t ≤ left' + 1`,
       `hpiv` (the pivot is in range and odd in `stt1`), `hT : Target …`, `hin : InputOK f sec`. -/
  -- the branching
  subst hres
  obtain ⟨x, stt', u', hI2, hchild, hsub⟩ :=
    grow_branch orc hin hT E left' s stt1 C t pu.1.pivot pu.1.list pu.2 hI1 hP hb hpiv.1 hpiv.2 h
  exact ⟨left', x, stt', u', rfl, hI2, hchild, hsub⟩

theorem grow_sound (orc : Oracle U) (hin : InputOK f sec) (hT : Target f sec hin.comm W root v) :
    ∀ (left : ℕ) (E : Option ℕ) (s : List ℕ) (stt : St) (u : U),
      (grow orc (mkCtx f sec) root.length W (zeros f.n) E left s stt u).1 = true →
      Inv f v s stt → wt v ≤ s.length + left →
      E ≠ none ∧ ∃ sub ∈ (grow orc (mkCtx f sec) root.length W (zeros f.n) E left s stt u).2.2,
        Inv f v sub.s sub.stt ∧ wt v ≤ sub.s.length + sub.left := by
  intro left
  induction left with
  | zero =>
    intro E s stt u h hI hb
    rcases grow_node orc hin hT E 0 s stt u h hI hb with
      ⟨hE, hl⟩ | ⟨left', x, stt', u', hl, -⟩
    · refine ⟨by rw [hE]; simp, ⟨0, s, stt⟩, by rw [hl]; simp, hI, hb⟩
    · omega
  | succ n ih =>
    intro E s stt u h hI hb
    rcases grow_node orc hin hT E (n + 1) s stt u h hI hb with
      ⟨hE, hl⟩ | ⟨left', x, stt', u', hl, hI', hc, hsub⟩
    · refine ⟨by rw [hE]; simp, ⟨n + 1, s, stt⟩, by rw [hl]; simp, hI, hb⟩
    · have hl' : left' = n := by omega
      subst hl'
      obtain ⟨hE', sub, hmem, hIs, hbs⟩ := ih (E.map (fun e => e - 1)) (x :: s) stt' u' hc hI'
        (by rw [List.length_cons]; omega)
      refine ⟨?_, sub, hsub sub hmem, hIs, hbs⟩
      rintro rfl
      exact hE' rfl

theorem root_inv {comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0}
    (hT : Target f sec comm W root v) (hroot : root.Nodup) :
    Inv f v root (root.foldl (fun a x => wr a x 1) (zeros f.n)) := by
  have hlt : ∀ x ∈ root, x < f.n := by
    intro x hx
    obtain ⟨h, -⟩ := hT.2.2.1 x hx
    exact h
  have hrd : ∀ y, rd (root.foldl (fun a x => wr a x 1) (zeros f.n)) y
      = if y ∈ root then 1 else 0 := by
    intro y
    rw [rd_setList 1 root _ (by rw [size_zeros]; exact hlt) y, rd_zeros]
  refine ⟨?_, hlt, ?_, ?_, ?_, ?_, hroot⟩
  · rw [size_setList, size_zeros]
  · intro q hq
    obtain ⟨_, hv⟩ := hT.2.2.1 q.val hq
    exact hv
  · intro y
    rw [hrd]
    by_cases hy : y ∈ root
    · rw [ite_eq_left hy]
      exact ⟨fun _ => hy, fun _ => rfl⟩
    · rw [ite_eq_right hy]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hy⟩
  · intro q hq
    rw [hrd] at hq
    split_ifs at hq <;> exact absurd hq (by decide)
  · intro y
    rw [hrd]
    split_ifs
    · right; left; rfl
    · left; rfl

/-! ### I. Parts -/

theorem subsRun_true (orc : Oracle U) (cx : Ctx) (W : ℕ) (z0 : St) (u0 : U) (root : List ℕ)
    (R r : ℕ) : ∀ (subs : List Sub) (i : ℕ) (acc : List U),
      (subsRun orc cx W z0 u0 root R r i subs acc).1 = true →
      ∀ (k : ℕ) (hk : k < subs.length), (i + k) % R = r →
        ∃ u, (grow orc cx root.length W z0 none subs[k].left subs[k].s subs[k].stt u).1 = true
  | [], i, acc, _, k, hk, _ => by simp at hk
  | sub :: rest, i, acc, h, k, hk, hkr => by
    rw [subsRun] at h
    split at h
    · dsimp only at h
      split at h
      · rename_i hres
        cases k with
        | zero => exact ⟨_, hres⟩
        | succ k =>
          have h1 := subsRun_true orc cx W z0 u0 root R r rest (i + 1) _ h k
            (by simpa using hk) (by rw [← hkr]; congr 1; omega)
          simpa using h1
      · exact (Bool.false_ne_true h).elim
    · rename_i hir
      cases k with
      | zero =>
        exfalso
        apply hir
        rw [Nat.add_zero] at hkr
        exact beq_iff_eq.2 hkr
      | succ k =>
        have h1 := subsRun_true orc cx W z0 u0 root R r rest (i + 1) _ h k
          (by simpa using hk) (by rw [← hkr]; congr 1; omega)
        simpa using h1

theorem rootPart_true (orc : Oracle U) (cx : Ctx) (W : ℕ) (z0 : St) (u0 : U) (E R r : ℕ)
    (root : List ℕ) (h : (rootPart orc cx W z0 u0 E R r root).1 = true) :
    ∀ (stt : St) (top : Bool × U × List Sub), stt = root.foldl (fun a x => wr a x 1) z0 →
      top = grow orc cx root.length W z0 (some E) (W - root.length) root stt (orc.load u0 root) →
      (E = 0 ∧ (0 % R = r →
        ∃ u, (grow orc cx root.length W z0 none (W - root.length) root stt u).1 = true)) ∨
      (E ≠ 0 ∧ top.1 = true ∧ ∀ (k : ℕ) (hk : k < top.2.2.length), k % R = r →
        ∃ u, (grow orc cx root.length W z0 none top.2.2[k].left top.2.2[k].s top.2.2[k].stt
          u).1 = true) := by
  intro stt top hstt htop
  subst hstt htop
  unfold rootPart at h
  dsimp only at h
  split at h
  · rename_i hE
    left
    refine ⟨beq_iff_eq.1 hE, fun h0 => ?_⟩
    have h1 := subsRun_true orc cx W z0 u0 root R r _ 0 [] h 0 (by simp) (by simpa using h0)
    simpa using h1
  · rename_i hE
    right
    split at h
    · rename_i htop
      refine ⟨fun e => hE (beq_iff_eq.2 e), htop, fun k hk hkr => ?_⟩
      exact subsRun_true orc cx W z0 u0 root R r _ 0 _ h k hk (by simpa using hkr)
    · exact (Bool.false_ne_true h).elim

end Growth

end Grow

/-- **Soundness of the growth phase.**  If, for one split depth `E`, the parts `(R, r)` listed in
`parts` of the growth from the root polygon `root` all return `true`, and every number is `r`
modulo `R` for one of them, then no operator of the kind followed (`Target`) contains `root`. -/
theorem rootPart_sound {U : Type} (orc : Oracle U) (f : CodeFile) (sec : Sec) (hin : InputOK f sec)
    (W : ℕ) (u0 : U) (root : List ℕ) (hroot : root.Nodup) (E : ℕ) (parts : List (ℕ × ℕ))
    (hparts : ∀ p ∈ parts, (rootPart orc (mkCtx f sec) W (zeros f.n) u0 E p.1 p.2 root).1 = true)
    (hcover : ∀ i : ℕ, ∃ p ∈ parts, i % p.1 = p.2)
    (v : Fin f.n → ZMod 2) : ¬ Target f sec hin.comm W root v := by
  intro hT
  have hI0 : Grow.Inv f v root (root.foldl (fun a x => wr a x 1) (zeros f.n)) :=
    Grow.root_inv hT hroot
  have hb0 : wt v ≤ root.length + (W - root.length) := by
    have := hT.2.1
    omega
  obtain ⟨p0, hp0, hpr0⟩ := hcover 0
  rcases Grow.rootPart_true orc _ W _ u0 E p0.1 p0.2 root (hparts p0 hp0) _ _ rfl rfl with
    ⟨-, h0⟩ | ⟨hE, htop, -⟩
  · obtain ⟨u, hu⟩ := h0 hpr0
    exact (Grow.grow_sound orc hin hT _ none root _ u hu hI0 hb0).1 rfl
  · obtain ⟨-, sub, hmem, hIs, hbs⟩ := Grow.grow_sound orc hin hT _ (some E) root _ _ htop hI0 hb0
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨p, hp, hpr⟩ := hcover k
    rcases Grow.rootPart_true orc _ W _ u0 E p.1 p.2 root (hparts p hp) _ _ rfl rfl with
      ⟨hE', -⟩ | ⟨-, -, hall⟩
    · exact hE hE'
    · obtain ⟨u, hu⟩ := hall k hk hpr
      exact (Grow.grow_sound orc hin hT _ none _ _ u hu hIs hbs).1 rfl

end QEDVerify.Check07.G
#print axioms QEDVerify.Check07.G.rootPart_sound
