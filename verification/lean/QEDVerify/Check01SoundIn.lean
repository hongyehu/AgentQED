/-
Soundness of `check01`, part 4: from the input file to the facts the search uses.

* `InFacts.of_inputOK`: what `inputOK f sx T = true` says, as propositions (`Facts T` and the
  statements about the rows of the file).
* `kerChar`: a vector has zero syndrome for the rows of the file iff all fibres of the three
  labels (position, U-vertex, V-vertex) on its support are even (C1-R1, R2, R3).
* `stab_mem_ker`, `comm_of_inFacts`: every stabilizer row has zero syndrome (`hx · hzᵀ = 0`).
* `isStab_sound`: `T.isStab qs = true` implies that `qs` is a sum of stabilizer rows (the
  only direction the soundness theorem needs).
-/
import QEDVerify.Check01SoundB1

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QEDVerify.Check01

open Finset QEDVerify QEDVerify.Code01

/-! ### Rows of the file as sets of qubits -/

/-- The set of qubits `q ∈ {0, …, N-1}` whose number occurs in the list `l`. -/
def rowSet (N : ℕ) (l : List ℕ) : Finset (Fin N) := Finset.univ.filter fun q => q.val ∈ l

theorem mem_rowSet {N : ℕ} {l : List ℕ} {q : Fin N} : q ∈ rowSet N l ↔ q.val ∈ l := by
  unfold rowSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩

/-- Syndrome rows of the sector. -/
def chkRow (f : CodeFile) (sx : Bool) : Fin (checks f sx).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((checks f sx).get i)

/-- Stabilizer rows of the sector. -/
def stbRow (f : CodeFile) (sx : Bool) : Fin (stabs f sx).length → Finset (Fin f.n) :=
  fun k => rowSet f.n ((stabs f sx).get k)

theorem rowSet_map_val {N : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < N) :
    (rowSet N l).map Fin.valEmbedding = l.toFinset := by
  ext x
  rw [Finset.mem_map, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mem_rowSet.1 hq
  · intro hx
    exact ⟨⟨x, hlt x hx⟩, mem_rowSet.2 hx, rfl⟩

theorem card_rowSet {N : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < N) :
    (rowSet N l).card = l.length := by
  rw [← Finset.card_map Fin.valEmbedding, rowSet_map_val hlt, List.toFinset_card_of_nodup hnd]

theorem nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x l ih =>
    rw [nodupB, Bool.and_eq_true, ih, List.nodup_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hx => ?_, h2⟩
      rw [contains_true hx] at h1
      simp at h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [contains_false h1]; rfl

/-! ### What `inputOK` says -/

structure InFacts (f : CodeFile) (sx : Bool) (T : Tabs) : Prop where
  facts : Facts T
  hn : T.n = f.n
  stabA : T.stabA.toList = stabs f sx
  shift : T.step = 1 → shiftTest T (stabs f sx) = true
  rows : ∀ r ∈ checks f sx, r.length = 8 ∧ r.Nodup ∧ (∀ x ∈ r, x < T.n) ∧
    (sameOn T.ps r = true ∨ sameOn T.cu r = true ∨ sameOn T.cv r = true)
  cover : ∀ x < T.n,
    coverRow (checks f sx).toArray T.ps (getElem! T.rowPos x) x = true ∧
    coverRow (checks f sx).toArray T.cu (getElem! T.rowU x) x = true ∧
    coverRow (checks f sx).toArray T.cv (getElem! T.rowV x) x = true
  stabRows : ∀ g ∈ stabs f sx, g.Nodup ∧ (∀ x ∈ g, x < T.n) ∧ evenLab (g.map T.ps) = true ∧
    evenLab (g.map T.cu) = true ∧ evenLab (g.map T.cv) = true

theorem InFacts.of_inputOK {f : CodeFile} {sx : Bool} {T : Tabs} (h : inputOK f sx T = true) :
    InFacts f sx T := by
  unfold inputOK at h
  simp only [Bool.and_eq_true, allLt_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := g1
  have a1' : T.n = f.n := beq_iff_eq.1 a1
  have a2' : T.P = 64 * T.L := beq_iff_eq.1 a2
  have a4' : T.VV = 2 * T.side := beq_iff_eq.1 a4
  have a5' : T.n = 8 * T.P := beq_iff_eq.1 a5
  have a6' : 0 < T.L := of_decide_eq_true a6
  have a7' : T.step = 1 ∨ T.step = T.L := by
    rcases Bool.or_eq_true_iff.1 a7 with h1 | h1
    · exact Or.inl (beq_iff_eq.1 h1)
    · exact Or.inr (beq_iff_eq.1 h1)
  have a8' : T.step = 1 → shiftTest T (stabs f sx) = true := by
    intro hs
    rcases Bool.or_eq_true_iff.1 a8 with h1 | h1
    · exact absurd hs (bne_iff_ne.1 h1)
    · exact h1
  have a9' : T.stabA.toList = stabs f sx := beq_iff_eq.1 a9
  have G3 : ∀ a < 8, ∀ p < T.P, T.q a p < T.n ∧ T.sl (T.q a p) = a ∧ T.ps (T.q a p) = p ∧
      T.u a p < T.side ∧ T.side ≤ T.v a p ∧ T.v a p < T.VV ∧
      (∃ i < 8, T.incAt a (T.u a p) i = p) ∧ (∃ i < 8, T.incAt a (T.v a p) i = p) ∧
      ∀ i < 8, (T.u a (T.incAt a (T.u a p) i) = T.u a p ∧ T.v a (T.incAt a (T.u a p) i) = T.v a p) →
        T.incAt a (T.u a p) i = p := by
    intro a ha p hp
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩ := g3 a ha p hp
    refine ⟨of_decide_eq_true b1, beq_iff_eq.1 b2, beq_iff_eq.1 b3, of_decide_eq_true b4,
      of_decide_eq_true b5, of_decide_eq_true b6, ?_, ?_, ?_⟩
    · obtain ⟨i, hi, h1⟩ := (anyLt_iff _ _).1 b7
      exact ⟨i, hi, beq_iff_eq.1 h1⟩
    · obtain ⟨i, hi, h1⟩ := (anyLt_iff _ _).1 b8
      exact ⟨i, hi, beq_iff_eq.1 h1⟩
    · intro i hi ⟨h1, h2⟩
      have h3 := b9 i hi
      rw [beq_iff_eq.2 h1, beq_iff_eq.2 h2] at h3
      simpa using h3
  have F : Facts T := by
    refine ⟨a6', a2', a5', a4', a7', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact of_decide_eq_true (g2 x hx).1.1
    · intro x hx; exact of_decide_eq_true (g2 x hx).1.2
    · intro x hx; exact beq_iff_eq.1 (g2 x hx).2
    · intro a ha p hp; exact (G3 a ha p hp).1
    · intro a ha p hp; exact (G3 a ha p hp).2.1
    · intro a ha p hp; exact (G3 a ha p hp).2.2.1
    · intro a ha p hp; exact (G3 a ha p hp).2.2.2.1
    · intro a ha p hp; exact (G3 a ha p hp).2.2.2.2.1
    · intro a ha p hp; exact (G3 a ha p hp).2.2.2.2.2.1
    · intro a ha p hp; exact (G3 a ha p hp).2.2.2.2.2.2.1
    · intro a ha p hp; exact (G3 a ha p hp).2.2.2.2.2.2.2.1
    · intro a ha p hp p' hp' hu hv
      obtain ⟨i, hi, hinc⟩ := (G3 a ha p' hp').2.2.2.2.2.2.1
      rw [← hu] at hinc
      have h1 := (G3 a ha p hp).2.2.2.2.2.2.2.2 i hi
      rw [hinc] at h1
      exact (h1 ⟨hu.symm, hv.symm⟩).symm
    · intro a ha s hs; exact beq_iff_eq.1 (g7 a ha s hs).1
    · intro a ha s hs p hp
      have h1 := (g7 a ha s hs).2 p hp
      exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2⟩
  refine ⟨F, a1', a9', a8', ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := g4 r hr
    refine ⟨beq_iff_eq.1 c1, (nodupB_iff r).1 c2, fun x hx => of_decide_eq_true (c3 x hx), ?_⟩
    rcases Bool.or_eq_true_iff.1 c4 with h1 | h1
    · rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)
  · intro x hx
    exact ⟨(g5 x hx).1.1, (g5 x hx).1.2, (g5 x hx).2⟩
  · intro g hg
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := g6 g hg
    exact ⟨(nodupB_iff g).1 c1, fun x hx => of_decide_eq_true (c2 x hx), c3, c4, c5⟩

/-! ### The three labels and the kernel -/

def lp (T : Tabs) {N : ℕ} (e : Fin N) : ℕ := T.ps e.val
def lu (T : Tabs) {N : ℕ} (e : Fin N) : ℕ × ℕ := T.cu e.val
def lv (T : Tabs) {N : ℕ} (e : Fin N) : ℕ × ℕ := T.cv e.val

theorem card_fibre_le {N : ℕ} (X : Finset (Fin N)) (g : ℕ → ℕ)
    (h : ∀ e ∈ X, ∃ i < 8, e.val = g i) : X.card ≤ 8 := by
  have h1 : X.map Fin.valEmbedding ⊆ (Finset.range 8).image g := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨i, hi, h2⟩ := h e he
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, h2.symm⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map] at h2
  exact h2.trans (Finset.card_image_le.trans (by simp))

section Ker

variable {f : CodeFile} {sx : Bool} {T : Tabs} (I : InFacts f sx T)

include I

theorem lt_n (e : Fin f.n) : e.val < T.n := by rw [I.hn]; exact e.isLt

theorem fibre_lp_le (y : ℕ) :
    ((univ : Finset (Fin f.n)).filter fun e => T.ps e.val = y).card ≤ 8 := by
  apply card_fibre_le _ (fun a => T.q a y)
  intro e he
  have h1 : T.ps e.val = y := (Finset.mem_filter.1 he).2
  refine ⟨T.sl e.val, I.facts.sl_lt _ (lt_n I e), ?_⟩
  rw [← h1]
  exact (I.facts.q_sl_ps _ (lt_n I e)).symm

theorem fibre_lu_le (y : ℕ × ℕ) :
    ((univ : Finset (Fin f.n)).filter fun e => T.cu e.val = y).card ≤ 8 := by
  apply card_fibre_le _ (fun i => T.q y.1 (T.incAt y.1 y.2 i))
  intro e he
  have h1 : T.cu e.val = y := (Finset.mem_filter.1 he).2
  have h2 : T.sl e.val = y.1 := congrArg Prod.fst h1
  have h3 : T.u (T.sl e.val) (T.ps e.val) = y.2 := congrArg Prod.snd h1
  obtain ⟨i, hi, hinc⟩ := I.facts.inc_u _ (I.facts.sl_lt _ (lt_n I e)) _ (I.facts.ps_lt _ (lt_n I e))
  refine ⟨i, hi, ?_⟩
  rw [← h2, ← h3, hinc]
  exact (I.facts.q_sl_ps _ (lt_n I e)).symm

theorem fibre_lv_le (y : ℕ × ℕ) :
    ((univ : Finset (Fin f.n)).filter fun e => T.cv e.val = y).card ≤ 8 := by
  apply card_fibre_le _ (fun i => T.q y.1 (T.incAt y.1 y.2 i))
  intro e he
  have h1 : T.cv e.val = y := (Finset.mem_filter.1 he).2
  have h2 : T.sl e.val = y.1 := congrArg Prod.fst h1
  have h3 : T.v (T.sl e.val) (T.ps e.val) = y.2 := congrArg Prod.snd h1
  obtain ⟨i, hi, hinc⟩ := I.facts.inc_v _ (I.facts.sl_lt _ (lt_n I e)) _ (I.facts.ps_lt _ (lt_n I e))
  refine ⟨i, hi, ?_⟩
  rw [← h2, ← h3, hinc]
  exact (I.facts.q_sl_ps _ (lt_n I e)).symm

omit I in
/-- A row with 8 distinct qubits inside a fibre that has at most 8 elements is that fibre. -/
theorem row_parity_iff {β : Type} [DecidableEq β] {N : ℕ} (lab : ℕ → β) (y : β)
    (hb : ((univ : Finset (Fin N)).filter fun e => lab e.val = y).card ≤ 8) {r : List ℕ}
    (hnd : r.Nodup) (hlt : ∀ x ∈ r, x < N) (hlen : r.length = 8) (hsame : ∀ x ∈ r, lab x = y)
    (v : Fin N → ZMod 2) :
    parityOn (rowSet N r) v = 0 ↔ Even (fib (fun e : Fin N => lab e.val) (supp v) y) := by
  have h1 : rowSet N r = univ.filter fun e : Fin N => lab e.val = y := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ e, hsame _ (mem_rowSet.1 he)⟩
    · rw [card_rowSet hnd hlt, hlen]; exact hb
  rw [h1]
  exact parityOn_fibre_eq_zero_iff (fun e : Fin N => lab e.val) y v

omit I in
theorem sameOn_spec {β : Type} [BEq β] [LawfulBEq β] (lab : ℕ → β) {r : List ℕ}
    (h : sameOn lab r = true) (hne : r ≠ []) : ∃ y, ∀ x ∈ r, lab x = y := by
  cases r with
  | nil => exact absurd rfl hne
  | cons x l =>
    refine ⟨lab x, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · rfl
    · unfold sameOn at h
      rw [List.all_eq_true] at h
      exact beq_iff_eq.1 (h z hz)

omit I in
theorem coverRow_spec {β : Type} [BEq β] [LawfulBEq β] {chk : List (List ℕ)} (lab : ℕ → β)
    {i x : ℕ} (h : coverRow chk.toArray lab i x = true) :
    ∃ hi : i < chk.length, x ∈ chk.get ⟨i, hi⟩ ∧ ∀ z ∈ chk.get ⟨i, hi⟩, lab z = lab x := by
  unfold coverRow at h
  simp only [List.getElem?_toArray, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : x ∈ (chk[i]?).getD [] := List.contains_iff_mem.1 h1
  cases hc : chk[i]? with
  | none => rw [hc] at h3; simp at h3
  | some r =>
    rw [hc] at h3 h2
    obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.1 hc
    refine ⟨hi, ?_, ?_⟩
    · show x ∈ chk[i]
      rw [hr]; exact h3
    · intro z hz
      have hz' : z ∈ chk[i] := hz
      rw [hr] at hz'
      exact beq_iff_eq.1 (h2 z hz')

/-- **C1-R1 – R3 on the file.**  Zero syndrome for the rows of the file is: every position,
every U-vertex and every V-vertex is met an even number of times. -/
theorem kerChar (v : Fin f.n → ZMod 2) :
    v ∈ kerOf (chkRow f sx) ↔
      FibEven (lp T) (supp v) ∧ FibEven (lu T) (supp v) ∧ FibEven (lv T) (supp v) := by
  have hrow : ∀ i : Fin (checks f sx).length, (checks f sx).get i ∈ checks f sx :=
    fun i => List.get_mem _ _
  have rowfacts : ∀ i : Fin (checks f sx).length, ((checks f sx).get i).Nodup ∧
      (∀ x ∈ (checks f sx).get i, x < f.n) ∧ ((checks f sx).get i).length = 8 := by
    intro i
    obtain ⟨h1, h2, h3, _⟩ := I.rows _ (hrow i)
    exact ⟨h2, fun x hx => by rw [← I.hn]; exact h3 x hx, h1⟩
  constructor
  · intro hv
    have key : ∀ {β : Type} [DecidableEq β] [BEq β] [LawfulBEq β] (lab : ℕ → β)
        (rw' : Array ℕ),
        (∀ y, ((univ : Finset (Fin f.n)).filter fun e => lab e.val = y).card ≤ 8) →
        (∀ x < T.n, coverRow (checks f sx).toArray lab (getElem! rw' x) x = true) →
        FibEven (fun e : Fin f.n => lab e.val) (supp v) := by
      intro β _ _ _ lab rw' hb hcov y
      by_cases hy : ∃ e : Fin f.n, lab e.val = y
      · obtain ⟨e, he⟩ := hy
        obtain ⟨hi, _, hsame⟩ := coverRow_spec lab (hcov e.val (lt_n I e))
        obtain ⟨r1, r2, r3⟩ := rowfacts ⟨_, hi⟩
        have h1 := hv ⟨_, hi⟩
        exact (row_parity_iff lab y (hb y) r1 r2 r3 (fun z hz => (hsame z hz).trans he) v).1 h1
      · have h0 : fib (fun e : Fin f.n => lab e.val) (supp v) y = 0 := by
          by_contra hne
          obtain ⟨e, _, he⟩ := fib_pos_iff.1 (Nat.pos_of_ne_zero hne)
          exact hy ⟨e, he⟩
        rw [h0]; exact Even.zero
    exact ⟨key T.ps T.rowPos (fibre_lp_le I) (fun x hx => (I.cover x hx).1),
      key T.cu T.rowU (fibre_lu_le I) (fun x hx => (I.cover x hx).2.1),
      key T.cv T.rowV (fibre_lv_le I) (fun x hx => (I.cover x hx).2.2)⟩
  · rintro ⟨h1, h2, h3⟩ i
    obtain ⟨r1, r2, r3⟩ := rowfacts i
    have hne : (checks f sx).get i ≠ [] := by
      intro h; rw [h] at r3; simp at r3
    show parityOn (rowSet f.n ((checks f sx).get i)) v = 0
    rcases (I.rows _ (hrow i)).2.2.2 with hs | hs | hs
    · obtain ⟨y, hy⟩ := sameOn_spec T.ps hs hne
      exact (row_parity_iff T.ps y (fibre_lp_le I y) r1 r2 r3 hy v).2 (h1 y)
    · obtain ⟨y, hy⟩ := sameOn_spec T.cu hs hne
      exact (row_parity_iff T.cu y (fibre_lu_le I y) r1 r2 r3 hy v).2 (h2 y)
    · obtain ⟨y, hy⟩ := sameOn_spec T.cv hs hne
      exact (row_parity_iff T.cv y (fibre_lv_le I y) r1 r2 r3 hy v).2 (h3 y)

omit I in
theorem fib_rowSet {β : Type} [DecidableEq β] {N : ℕ} (lab : ℕ → β) {g : List ℕ}
    (hnd : g.Nodup) (hlt : ∀ x ∈ g, x < N) (y : β) :
    fib (fun e : Fin N => lab e.val) (rowSet N g) y = (g.map lab).count y := by
  have h1 : (rowSet N g).filter (fun e => lab e.val = y) = rowSet N (g.filter fun x => lab x = y) := by
    ext e
    simp only [Finset.mem_filter, mem_rowSet, List.mem_filter, decide_eq_true_eq]
  unfold fib
  rw [h1, card_rowSet (hnd.filter _) (fun x hx => hlt x (List.mem_of_mem_filter hx)),
    List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1

omit I in
theorem evenLab_spec {β : Type} [DecidableEq β] (l : List β) (h : evenLab l = true) (y : β) :
    Even (l.count y) := by
  by_cases hy : y ∈ l
  · unfold evenLab at h
    rw [List.all_eq_true] at h
    exact Nat.even_iff.2 (beq_iff_eq.1 (h y hy))
  · rw [List.count_eq_zero_of_not_mem hy]; exact Even.zero

/-- Every stabilizer row has zero syndrome. -/
theorem stab_mem_ker (k : Fin (stabs f sx).length) :
    indicator (stbRow f sx k) ∈ kerOf (chkRow f sx) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := I.stabRows _ (List.get_mem (stabs f sx) k)
  have h2' : ∀ x ∈ (stabs f sx).get k, x < f.n := fun x hx => by rw [← I.hn]; exact h2 x hx
  rw [kerChar I, supp_indicator]
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · show Even (fib (fun e : Fin f.n => T.ps e.val) (rowSet f.n ((stabs f sx).get k)) y)
    rw [fib_rowSet T.ps h1 h2']; exact evenLab_spec _ h3 y
  · show Even (fib (fun e : Fin f.n => T.cu e.val) (rowSet f.n ((stabs f sx).get k)) y)
    rw [fib_rowSet T.cu h1 h2']; exact evenLab_spec _ h4 y
  · show Even (fib (fun e : Fin f.n => T.cv e.val) (rowSet f.n ((stabs f sx).get k)) y)
    rw [fib_rowSet T.cv h1 h2']; exact evenLab_spec _ h5 y

/-- `hx · hzᵀ = 0`, from the input check. -/
theorem comm_of_inFacts (i : Fin (checks f sx).length) (k : Fin (stabs f sx).length) :
    parityOn (chkRow f sx i) (indicator (stbRow f sx k)) = 0 :=
  stab_mem_ker I k i

end Ker

/-! ### Membership in the stabilizer span -/

/-- The vector whose support is the set of bits of `w`. -/
def vecOf (N : ℕ) (w : ℕ) : Fin N → ZMod 2 := fun q => if w.testBit q.val then 1 else 0

theorem vecOf_zero (N : ℕ) : vecOf N 0 = 0 := by
  funext q
  simp [vecOf]

theorem vecOf_xor (N a b : ℕ) : vecOf N (a ^^^ b) = vecOf N a + vecOf N b := by
  funext q
  simp only [vecOf, Nat.testBit_xor, Pi.add_apply]
  generalize a.testBit q.val = x
  generalize b.testBit q.val = y
  revert x y
  decide

theorem testBit_foldl_or (l : List ℕ) (w i : ℕ) :
    (l.foldl (fun w q => w ||| (1 <<< q)) w).testBit i = (w.testBit i || decide (i ∈ l)) := by
  induction l generalizing w with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = i
    · subst h; simp
    · have h' : ¬ i = x := fun e => h e.symm
      simp [h, h']

theorem vecOf_bitsOf (N : ℕ) (l : List ℕ) : vecOf N (bitsOf l) = indicator (rowSet N l) := by
  funext q
  unfold vecOf bitsOf indicator
  rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or]
  by_cases h : q.val ∈ l
  · rw [if_pos (by simpa using h), if_pos (mem_rowSet.2 h)]
  · rw [if_neg (by simpa using h), if_neg (fun h' => h (mem_rowSet.1 h'))]

theorem getElem!_set! (B : Array ℕ) (p w j : ℕ) :
    getElem! (B.set! p w) j = w ∨ getElem! (B.set! p w) j = getElem! B j := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : p = j
  · subst h
    by_cases h2 : p < B.size
    · left; simp [h2]
    · right; simp [h2]
  · right; simp [h]

section Span

variable {N : ℕ} (M : Submodule (ZMod 2) (Fin N → ZMod 2))

theorem insertB_inv : ∀ (fuel : ℕ) (B : Array ℕ) (w : ℕ),
    (∀ p : ℕ, vecOf N (getElem! B p) ∈ M) → vecOf N w ∈ M →
    ∀ p : ℕ, vecOf N (getElem! (insertB B fuel w) p) ∈ M := by
  intro fuel
  induction fuel with
  | zero => intro B w hB _ p; exact hB p
  | succ fuel ih =>
    intro B w hB hw p
    rw [insertB]
    by_cases h0 : w = 0
    · rw [if_pos h0]; exact hB p
    · rw [if_neg h0]
      by_cases hb : getElem! B w.log2 = 0
      · simp only [hb, if_true]
        rcases getElem!_set! B w.log2 w p with h1 | h1
        · rw [h1]; exact hw
        · rw [h1]; exact hB p
      · simp only [hb, if_false]
        apply ih _ _ hB
        rw [vecOf_xor]
        exact M.add_mem hw (hB _)

theorem foldl_insertB_inv (n : ℕ) : ∀ (rows : List (List ℕ)) (B : Array ℕ),
    (∀ r ∈ rows, vecOf N (bitsOf r) ∈ M) → (∀ p : ℕ, vecOf N (getElem! B p) ∈ M) →
    ∀ p : ℕ, vecOf N (getElem! (rows.foldl (fun B r => insertB B (n + 1) (bitsOf r)) B) p) ∈ M := by
  intro rows
  induction rows with
  | nil => intro B _ hB p; exact hB p
  | cons r rows ih =>
    intro B hr hB p
    rw [List.foldl_cons]
    exact ih _ (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr'))
      (insertB_inv M _ B _ hB (hr r List.mem_cons_self)) p

theorem reduceB_sound (B : Array ℕ) (hB : ∀ p : ℕ, vecOf N (getElem! B p) ∈ M) :
    ∀ (fuel w : ℕ), reduceB B fuel w = true → vecOf N w ∈ M := by
  intro fuel
  induction fuel with
  | zero => intro w h; rw [reduceB] at h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro w h
    rw [reduceB] at h
    by_cases h0 : w = 0
    · rw [h0, vecOf_zero]; exact M.zero_mem
    · rw [if_neg h0] at h
      by_cases hb : getElem! B w.log2 = 0
      · simp only [hb, if_true] at h
        exact absurd h Bool.false_ne_true
      · simp only [hb, if_false] at h
        have h1 := ih _ h
        rw [vecOf_xor] at h1
        have h2 := M.add_mem h1 (hB w.log2)
        rw [add_assoc, fun_add_self, add_zero] at h2
        exact h2

end Span

/-- If `isStab` accepts a list of qubits, their indicator is a sum of stabilizer rows. -/
theorem isStab_sound {f : CodeFile} {sx : Bool} {T : Tabs}
    (hbasis : T.basis = mkBasis f.n (stabs f sx)) {qs : List ℕ} (h : T.isStab qs = true) :
    indicator (rowSet f.n qs) ∈ rowSpace (stbRow f sx) := by
  rw [← vecOf_bitsOf]
  unfold Tabs.isStab at h
  refine reduceB_sound (rowSpace (stbRow f sx)) T.basis ?_ _ _ h
  rw [hbasis]
  unfold mkBasis
  apply foldl_insertB_inv
  · intro r hr
    obtain ⟨k, hk⟩ := List.get_of_mem hr
    rw [vecOf_bitsOf, ← hk]
    exact Submodule.subset_span ⟨k, rfl⟩
  · intro p
    have h0 : getElem! (Array.replicate f.n (0 : ℕ)) p = 0 := by
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      by_cases hp : p < f.n <;> simp [hp]
    rw [h0, vecOf_zero]
    exact Submodule.zero_mem _

end QEDVerify.Check01
