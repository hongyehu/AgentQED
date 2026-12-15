/-
Verified checker for the "patch cover" search: patches, cover and the walk over the blocks.

* `checks f sec`, `stabs f sec` — the syndrome rows and the stabilizer rows of a sector of the
  file, as sets of qubits `Fin f.n`.
* `three_mul_occ_le` — for tables that pass `geomOK`: a zero-syndrome word occupies at most a
  third of its weight in patches, in either layer (C29-R2).
* `covDFS_sound`, `exists_block` — the cover test: every set of at most `k` patches lies in a
  block (C29-R3, checked rather than assumed).
* `visit_sound` — the walk applies the test to every block (C29-R4).
* `stepB_fold`, `mem_rowsAB` — the rows of every qubit of the rectangle are presented to the
  elimination (C29-R5, R6 in one stage).
-/
import QEDVerify.Check29Chunk

namespace QEDVerify.Check29

open QEDVerify

/-! ### Rows as sets of qubits -/

/-- The set of qubits `q ∈ {0, …, N-1}` whose number occurs in the list `l`. -/
def rowSet (N : ℕ) (l : List ℕ) : Finset (Fin N) := Finset.univ.filter fun q => q.val ∈ l

theorem mem_rowSet {N : ℕ} {l : List ℕ} {q : Fin N} : q ∈ rowSet N l ↔ q.val ∈ l := by
  unfold rowSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩

/-- The syndrome rows of a sector of the file. -/
def checks (f : CodeFile) (sec : Sec) : Fin (hRows f sec).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((hRows f sec).get i)

/-- The stabilizer rows of a sector of the file. -/
def stabs (f : CodeFile) (sec : Sec) : Fin (sRows f sec).length → Finset (Fin f.n) :=
  fun i => rowSet f.n ((sRows f sec).get i)

theorem rowAt_cases (R : List (List ℕ)) (i : ℕ) :
    (∃ hi : i < R.length, rowAt R i = R.get ⟨i, hi⟩) ∨ rowAt R i = [] := by
  unfold rowAt
  by_cases hi : i < R.length
  · left
    refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rfl

/-- The parity of a kernel word on any row of the table (empty beyond the end) is zero. -/
theorem parity_rowAt {n : ℕ} {R : List (List ℕ)} {v : Fin n → ZMod 2}
    (hv : v ∈ kerOf (fun i : Fin R.length => rowSet n (R.get i))) (i : ℕ) :
    parityOn (rowSet n (rowAt R i)) v = 0 := by
  rcases rowAt_cases R i with ⟨hi, h⟩ | h
  · rw [h]
    exact hv ⟨i, hi⟩
  · rw [h]
    unfold parityOn
    apply Finset.sum_eq_zero
    intro q hq
    exact absurd (mem_rowSet.1 hq) List.not_mem_nil

/-- A row that meets the support of `v` in exactly one qubit has parity one. -/
theorem parity_single {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ZMod 2) (q : Fin n)
    (hq : q ∈ s) (hv : v q ≠ 0) (huniq : ∀ q' ∈ s, v q' ≠ 0 → q' = q) : parityOn s v = 1 := by
  unfold parityOn
  rw [Finset.sum_eq_single q]
  · exact zmod2_ne_zero.1 hv
  · intro q' hq' hne
    by_contra h
    exact hne (huniq q' hq' h)
  · intro h
    exact absurd hq h

/-! ### The patch geometry -/

theorem geom_row {R : List (List ℕ)} {b : Base} (h : geomOK R b = true) {l t j q : ℕ}
    (hl : l < 2) (ht : t < b.N) (hj : j < 9) (hq : q ∈ rowAt R (b.idx l t j)) :
    b.patch l q = t ∧ (b.lsyn l q).testBit j = true := by
  unfold geomOK at h
  have h1 := (and_true' (allR_iff.1 h l hl)).1
  have h2 := allR_iff.1 (allR_iff.1 h1 t ht) j hj
  have h3 := and_true' (List.all_eq_true.1 h2 q hq)
  exact ⟨beq_iff_eq.1 h3.1, h3.2⟩

theorem geom_qubit {R : List (List ℕ)} {b : Base} (h : geomOK R b = true) {l q : ℕ}
    (hl : l < 2) (hq : q < b.n) :
    b.lsyn l q ≠ 0 ∧ b.lsyn l q < 512 ∧ b.patch l q < b.N ∧
      (∀ j, j < 9 → (b.lsyn l q).testBit j = true → q ∈ rowAt R (b.idx l (b.patch l q) j)) ∧
      (∀ q', q' < b.n → q' ≠ q → b.patch l q' = b.patch l q → b.lsyn l q' ≠ b.lsyn l q) := by
  unfold geomOK at h
  have h1 := (and_true' (allR_iff.1 h l hl)).2
  have h2 := allR_iff.1 h1 q hq
  obtain ⟨h3, h4⟩ := and_true' h2
  obtain ⟨h5, h6⟩ := and_true' h3
  obtain ⟨h7, h8⟩ := and_true' h5
  obtain ⟨h9, h10⟩ := and_true' h7
  refine ⟨bne_iff_ne.1 h9, of_decide_eq_true h10, of_decide_eq_true h8, ?_, ?_⟩
  · intro j hj hbit
    have h11 := allR_iff.1 h6 j hj
    rw [hbit] at h11
    exact List.contains_iff_mem.1 h11
  · intro q' hq' hne hp
    have h11 := allR_iff.1 h4 q' hq'
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, bne_iff_ne] at h11
    rcases h11 with (h12 | h12) | h12
    · exact absurd h12 hne
    · exact absurd hp h12
    · exact h12

/-- No zero-syndrome word has, in a patch, a qubit whose local syndrome has a bit that no other
qubit of the word in that patch has. -/
theorem no_private_bit {n : ℕ} {R : List (List ℕ)} {b : Base} (hn : b.n = n)
    (hg : geomOK R b = true) {v : Fin n → ZMod 2}
    (hv : v ∈ kerOf (fun i : Fin R.length => rowSet n (R.get i))) {l : ℕ} (hl : l < 2)
    (q : Fin n) (hq : v q ≠ 0) {j : ℕ} (hj : j < 9) (hbit : (b.lsyn l q.val).testBit j = true)
    (hother : ∀ q' : Fin n, v q' ≠ 0 → b.patch l q'.val = b.patch l q.val → q' ≠ q →
      (b.lsyn l q'.val).testBit j = false) : False := by
  have hqn : q.val < b.n := by
    rw [hn]
    exact q.isLt
  obtain ⟨-, -, hN, hrows, -⟩ := geom_qubit hg hl hqn
  have hmem := hrows j hj hbit
  have hpar := parity_rowAt hv (b.idx l (b.patch l q.val) j)
  have hone := parity_single (rowSet n (rowAt R (b.idx l (b.patch l q.val) j))) v q
    (mem_rowSet.2 hmem) hq (by
      intro q' hq' hvq'
      by_contra hne
      obtain ⟨hp, hb'⟩ := geom_row hg hl hN hj (mem_rowSet.1 hq')
      rw [hother q' hvq' hp hne] at hb'
      exact Bool.false_ne_true hb')
  rw [hone] at hpar
  exact one_ne_zero hpar

/-- The part of the support of `v` in patch `t` of layer `l`. -/
def inPatch {n : ℕ} (b : Base) (l : ℕ) (v : Fin n → ZMod 2) (t : ℕ) : Finset (Fin n) :=
  (supp v).filter fun q => b.patch l q.val = t

/-- The patches of layer `l` that `v` occupies. -/
def occ {n : ℕ} (b : Base) (l : ℕ) (v : Fin n → ZMod 2) : Finset ℕ :=
  (supp v).image fun q => b.patch l q.val

theorem le_two_pow_of_nine_le {j : ℕ} (hj : 9 ≤ j) : 512 ≤ 2 ^ j := by
  have h : (512 : ℕ) = 2 ^ 9 := by norm_num
  rw [h]
  exact Nat.pow_le_pow_right (by decide) hj

theorem exists_bit {x : ℕ} (hx : x ≠ 0) (hlt : x < 512) : ∃ j, j < 9 ∧ x.testBit j = true := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hx
  refine ⟨j, ?_, hj⟩
  by_contra hcon
  have h1 : x < 2 ^ j := Nat.lt_of_lt_of_le hlt (le_two_pow_of_nine_le (by omega))
  rw [Nat.testBit_lt_two_pow h1] at hj
  exact Bool.false_ne_true hj

theorem exists_diff_bit {x y : ℕ} (hne : x ≠ y) (hx : x < 512) (hy : y < 512) :
    ∃ j, j < 9 ∧ x.testBit j ≠ y.testBit j := by
  by_contra hcon
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 9
  · by_contra h
    exact hcon ⟨j, hj, h⟩
  · have h1 : x < 2 ^ j := Nat.lt_of_lt_of_le hx (le_two_pow_of_nine_le (by omega))
    have h2 : y < 2 ^ j := Nat.lt_of_lt_of_le hy (le_two_pow_of_nine_le (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- An occupied patch holds at least three qubits of a zero-syndrome word. -/
theorem three_le_inPatch {n : ℕ} {R : List (List ℕ)} {b : Base} (hn : b.n = n)
    (hg : geomOK R b = true) {v : Fin n → ZMod 2}
    (hv : v ∈ kerOf (fun i : Fin R.length => rowSet n (R.get i))) {l : ℕ} (hl : l < 2)
    {t : ℕ} (ht : t ∈ occ b l v) : 3 ≤ (inPatch b l v t).card := by
  have hlt : ∀ q : Fin n, q.val < b.n := fun q => by
    rw [hn]
    exact q.isLt
  have hmemP : ∀ q : Fin n, q ∈ inPatch b l v t ↔ v q ≠ 0 ∧ b.patch l q.val = t := by
    intro q
    unfold inPatch
    rw [Finset.mem_filter, mem_supp]
  have h0 : (inPatch b l v t).card ≠ 0 := by
    obtain ⟨q, hq, hqt⟩ := Finset.mem_image.1 ht
    intro hcard
    have hempty := Finset.card_eq_zero.1 hcard
    have : q ∈ inPatch b l v t := (hmemP q).2 ⟨mem_supp.1 hq, hqt⟩
    rw [hempty] at this
    exact absurd this (Finset.notMem_empty q)
  have h1 : (inPatch b l v t).card ≠ 1 := by
    intro hcard
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hcard
    have hqm : q ∈ inPatch b l v t := by
      rw [hq]
      exact Finset.mem_singleton_self q
    obtain ⟨hvq, hqt⟩ := (hmemP q).1 hqm
    obtain ⟨hne, h512, -, -, -⟩ := geom_qubit hg hl (hlt q)
    obtain ⟨j, hj, hbit⟩ := exists_bit hne h512
    apply no_private_bit hn hg hv hl q hvq hj hbit
    intro q' hvq' hp hneq
    exfalso
    have : q' ∈ inPatch b l v t := (hmemP q').2 ⟨hvq', hp.trans hqt⟩
    rw [hq] at this
    exact hneq (Finset.mem_singleton.1 this)
  have h2 : (inPatch b l v t).card ≠ 2 := by
    intro hcard
    obtain ⟨q1, q2, hne, hq⟩ := Finset.card_eq_two.1 hcard
    have hm1 : q1 ∈ inPatch b l v t := by
      rw [hq]
      exact Finset.mem_insert_self q1 _
    have hm2 : q2 ∈ inPatch b l v t := by
      rw [hq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q2)
    obtain ⟨hv1, ht1⟩ := (hmemP q1).1 hm1
    obtain ⟨hv2, ht2⟩ := (hmemP q2).1 hm2
    obtain ⟨-, h512a, -, -, hdist⟩ := geom_qubit hg hl (hlt q1)
    obtain ⟨-, h512b, -, -, -⟩ := geom_qubit hg hl (hlt q2)
    have hval : q2.val ≠ q1.val := fun h => hne (Fin.ext h).symm
    have hsyn : b.lsyn l q1.val ≠ b.lsyn l q2.val := fun h =>
      hdist q2.val (hlt q2) hval (ht2.trans ht1.symm) h.symm
    obtain ⟨j, hj, hdiff⟩ := exists_diff_bit hsyn h512a h512b
    have only : ∀ q' : Fin n, v q' ≠ 0 → b.patch l q'.val = t → q' = q1 ∨ q' = q2 := by
      intro q' hvq' hp
      have : q' ∈ inPatch b l v t := (hmemP q').2 ⟨hvq', hp⟩
      rw [hq] at this
      rcases Finset.mem_insert.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.1 h)
    cases hb1 : (b.lsyn l q1.val).testBit j with
    | true =>
      have hb2 : (b.lsyn l q2.val).testBit j = false := by
        rw [hb1] at hdiff
        cases h : (b.lsyn l q2.val).testBit j with
        | true => exact absurd h.symm hdiff
        | false => rfl
      apply no_private_bit hn hg hv hl q1 hv1 hj hb1
      intro q' hvq' hp hneq
      rcases only q' hvq' (hp.trans ht1) with h | h
      · exact absurd h hneq
      · rw [h]
        exact hb2
    | false =>
      have hb2 : (b.lsyn l q2.val).testBit j = true := by
        rw [hb1] at hdiff
        cases h : (b.lsyn l q2.val).testBit j with
        | true => rfl
        | false => exact absurd h.symm hdiff
      apply no_private_bit hn hg hv hl q2 hv2 hj hb2
      intro q' hvq' hp hneq
      rcases only q' hvq' (hp.trans ht2) with h | h
      · rw [h]
        exact hb1
      · exact absurd h hneq
  omega

/-- C29-R2: a zero-syndrome word occupies at most a third of its weight in patches. -/
theorem three_mul_occ_le {n : ℕ} {R : List (List ℕ)} {b : Base} (hn : b.n = n)
    (hg : geomOK R b = true) {v : Fin n → ZMod 2}
    (hv : v ∈ kerOf (fun i : Fin R.length => rowSet n (R.get i))) {l : ℕ} (hl : l < 2) :
    3 * (occ b l v).card ≤ wt v := by
  have hmaps : ((supp v : Finset (Fin n)) : Set (Fin n)).MapsTo
      (fun q => b.patch l q.val) (occ b l v) := by
    intro q hq
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hq))
  unfold wt
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have h1 : ∀ t ∈ occ b l v, 3 ≤ ((supp v).filter fun q => b.patch l q.val = t).card :=
    fun t ht => three_le_inPatch hn hg hv hl ht
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm] at h2
  exact h2

/-! ### The cover -/

theorem testBit_one_shiftLeft (k i : ℕ) : (1 <<< k).testBit i = true ↔ k = i := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

theorem testBit_foldl_or (i : ℕ) :
    ∀ (l : List ℕ) (a : ℕ), (l.foldl (fun a q => a ||| (1 <<< q)) a).testBit i = true ↔
      (a.testBit i = true ∨ i ∈ l) := by
  intro l
  induction l with
  | nil =>
    intro a
    constructor
    · intro h
      exact Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd h List.not_mem_nil
  | cons x r ih =>
    intro a
    have h0 := ih (a ||| (1 <<< x))
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft] at h0
    constructor
    · intro h
      rcases h0.1 h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (h ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rintro (h | h)
      · exact h0.2 (Or.inl (Or.inl h))
      · rcases List.mem_cons.1 h with h | h
        · exact h0.2 (Or.inl (Or.inr h.symm))
        · exact h0.2 (Or.inr h)

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  have h0 := testBit_foldl_or i l 0
  constructor
  · intro h
    rcases h0.1 h with h | h
    · rw [Nat.zero_testBit] at h
      exact absurd h Bool.false_ne_true
    · exact h
  · intro h
    exact h0.2 (Or.inr h)

theorem covDFS_cons (e : ℕ) (es : List ℕ) (k : ℕ) (cs : List ℕ) :
    covDFS (e :: es) (k + 1) cs =
      (!cs.isEmpty && (covDFS es (k + 1) cs && covDFS es k (cs.filter fun A => A.testBit e))) :=
  rfl

theorem covDFS_nonempty : ∀ (es : List ℕ) (k : ℕ) (cs : List ℕ), covDFS es k cs = true →
    ∃ A, A ∈ cs := by
  intro es k cs h
  have h1 : (!cs.isEmpty) = true := by
    cases es with
    | nil => exact h
    | cons e es =>
      have h2 : covDFS (e :: es) k cs = (!cs.isEmpty && _) := rfl
      rw [h2] at h
      exact (and_true' h).1
  cases cs with
  | nil => exact absurd h1 (by decide)
  | cons A cs => exact ⟨A, List.mem_cons_self⟩

/-- The cover test: every sublist of `es` with at most `k` elements lies in one of the masks. -/
theorem covDFS_sound : ∀ (es : List ℕ) (k : ℕ) (cs : List ℕ), covDFS es k cs = true →
    ∀ U : List ℕ, U.Sublist es → U.length ≤ k → ∃ A ∈ cs, ∀ t ∈ U, A.testBit t = true := by
  intro es
  induction es with
  | nil =>
    intro k cs h U hU _
    obtain ⟨A, hA⟩ := covDFS_nonempty [] k cs h
    rw [List.sublist_nil.1 hU]
    exact ⟨A, hA, fun t ht => absurd ht List.not_mem_nil⟩
  | cons e es ih =>
    intro k cs h U hU hlen
    cases k with
    | zero =>
      obtain ⟨A, hA⟩ := covDFS_nonempty _ 0 cs h
      have hnil : U = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
      rw [hnil]
      exact ⟨A, hA, fun t ht => absurd ht List.not_mem_nil⟩
    | succ k =>
      rw [covDFS_cons] at h
      obtain ⟨-, h1⟩ := and_true' h
      obtain ⟨h2, h3⟩ := and_true' h1
      cases hU with
      | cons _ hU' => exact ih (k + 1) cs h2 U hU' hlen
      | @cons_cons U' _ _ hU' =>
        obtain ⟨A, hA, hAt⟩ := ih k _ h3 U' hU' (Nat.le_of_succ_le_succ hlen)
        obtain ⟨hA1, hA2⟩ := List.mem_filter.1 hA
        refine ⟨A, hA1, ?_⟩
        intro t ht
        rcases List.mem_cons.1 ht with ht | ht
        · rw [ht]
          exact hA2
        · exact hAt t ht

/-- Every set of at most `k` patch numbers below `N` lies in a block. -/
theorem exists_block {N k : ℕ} {cover : List (List ℕ)}
    (h : covDFS (List.range N) k (cover.map maskOf) = true) (O : Finset ℕ)
    (hO : ∀ t ∈ O, t < N) (hcard : O.card ≤ k) : ∃ A ∈ cover, ∀ t ∈ O, t ∈ A := by
  have hsub : ((List.range N).filter fun t => decide (t ∈ O)).Sublist (List.range N) :=
    List.filter_sublist
  have hnd : ((List.range N).filter fun t => decide (t ∈ O)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hlen : ((List.range N).filter fun t => decide (t ∈ O)).length ≤ k := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Nat.le_trans (Finset.card_le_card ?_) hcard
    intro t ht
    exact of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 ht)).2
  obtain ⟨M, hM, hMt⟩ := covDFS_sound _ _ _ h _ hsub hlen
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hM
  refine ⟨A, hA, ?_⟩
  intro t ht
  apply (testBit_maskOf A t).1
  apply hMt
  exact List.mem_filter.2 ⟨List.mem_range.2 (hO t ht), decide_eq_true ht⟩

/-! ### The walk over the blocks -/

theorem mem_heads_aux : ∀ (blocks : List (List ℕ)) (acc : List ℕ),
    (∀ y ∈ acc, y ∈ blocks.foldl
      (fun acc B =>
        match B with
        | [] => acc
        | x :: _ => if acc.contains x then acc else acc ++ [x]) acc) ∧
    (∀ x r, (x :: r) ∈ blocks → x ∈ blocks.foldl
      (fun acc B =>
        match B with
        | [] => acc
        | x :: _ => if acc.contains x then acc else acc ++ [x]) acc) := by
  intro blocks
  induction blocks with
  | nil =>
    intro acc
    exact ⟨fun y hy => hy, fun x r h => absurd h List.not_mem_nil⟩
  | cons B blocks ih =>
    intro acc
    cases B with
    | nil =>
      obtain ⟨h1, h2⟩ := ih acc
      refine ⟨h1, ?_⟩
      intro x r h
      rcases List.mem_cons.1 h with h | h
      · exact absurd h (by simp)
      · exact h2 x r h
    | cons x0 r0 =>
      by_cases hc : acc.contains x0 = true
      · have hstep : ((x0 :: r0) :: blocks).foldl
            (fun acc B =>
              match B with
              | [] => acc
              | x :: _ => if acc.contains x then acc else acc ++ [x]) acc =
            blocks.foldl
              (fun acc B =>
                match B with
                | [] => acc
                | x :: _ => if acc.contains x then acc else acc ++ [x]) acc := by
          show blocks.foldl _ (if acc.contains x0 = true then acc else acc ++ [x0]) = _
          rw [ite_eq_left hc]
        obtain ⟨h1, h2⟩ := ih acc
        rw [hstep]
        refine ⟨h1, ?_⟩
        intro x r h
        rcases List.mem_cons.1 h with h | h
        · have hx : x = x0 := (List.cons.inj h).1
          rw [hx]
          exact h1 x0 (List.contains_iff_mem.1 hc)
        · exact h2 x r h
      · have hstep : ((x0 :: r0) :: blocks).foldl
            (fun acc B =>
              match B with
              | [] => acc
              | x :: _ => if acc.contains x then acc else acc ++ [x]) acc =
            blocks.foldl
              (fun acc B =>
                match B with
                | [] => acc
                | x :: _ => if acc.contains x then acc else acc ++ [x]) (acc ++ [x0]) := by
          show blocks.foldl _ (if acc.contains x0 = true then acc else acc ++ [x0]) = _
          rw [ite_eq_right hc]
        obtain ⟨h1, h2⟩ := ih (acc ++ [x0])
        rw [hstep]
        refine ⟨fun y hy => h1 y (List.mem_append_left _ hy), ?_⟩
        intro x r h
        rcases List.mem_cons.1 h with h | h
        · have hx : x = x0 := (List.cons.inj h).1
          rw [hx]
          exact h1 x0 (List.mem_append_right _ List.mem_cons_self)
        · exact h2 x r h

theorem mem_heads {blocks : List (List ℕ)} {x : ℕ} {r : List ℕ} (h : (x :: r) ∈ blocks) :
    x ∈ heads blocks :=
  (mem_heads_aux blocks []).2 x r h

theorem mem_tailsOf {blocks : List (List ℕ)} {x : ℕ} {r : List ℕ} (h : (x :: r) ∈ blocks) :
    r ∈ tailsOf x blocks := by
  unfold tailsOf
  rw [List.mem_filterMap]
  refine ⟨x :: r, h, ?_⟩
  show (if (x == x) = true then some r else none) = some r
  rw [ite_eq_left (beq_self_eq_true x)]

/-- The walk applies the test to every block of the right length. -/
theorem visit_sound (step : St → ℕ → St) (insp : St → Stats) :
    ∀ (d : ℕ) (blocks : List (List ℕ)) (st : St), (visit step insp d blocks st).bad = 0 →
      ∀ B ∈ blocks, B.length = d → (insp (B.foldl step st)).bad = 0 := by
  intro d
  induction d with
  | zero =>
    intro blocks st h B _ hlen
    rw [List.length_eq_zero_iff.1 hlen]
    exact h
  | succ d ih =>
    intro blocks st h B hB hlen
    cases B with
    | nil => exact absurd hlen (by simp)
    | cons x r =>
      have hdef : visit step insp (d + 1) blocks st =
          (heads blocks).foldl
            (fun acc h => acc + (visit step insp d (tailsOf h blocks) (step st h)).edge) {} := rfl
      rw [hdef] at h
      obtain ⟨-, h1⟩ := foldl_stats_bad
        (fun h => (visit step insp d (tailsOf h blocks) (step st h)).edge) _ _ h
      have h2 : (visit step insp d (tailsOf x blocks) (step st x)).bad = 0 := h1 x (mem_heads hB)
      exact ih _ _ h2 r (mem_tailsOf hB) (Nat.succ.inj hlen)

/-! ### The rows of a rectangle -/

theorem getD_ofFn_list {N : ℕ} (f : Fin N → List ℕ) (k : ℕ) :
    (Array.ofFn f).getD k [] = if h : k < N then f ⟨k, h⟩ else [] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases h : k < N
  · rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, dite_eq_right h]
    rfl

/-- The row of a qubit of the rectangle is in the list of its layer-1 patch. -/
theorem mem_rowsAB {b : Base} {A : List ℕ} {q : ℕ} (hq : q < b.n)
    (hA : b.pa.getD q 0 ∈ A) (hN : b.pb.getD q 0 < b.N) :
    b.g q ∈ (rowsAB b A).getD (b.pb.getD q 0) [] := by
  unfold rowsAB
  rw [getD_ofFn_list, dite_eq_left hN]
  apply List.mem_map.2
  refine ⟨q, ?_, rfl⟩
  apply List.mem_filter.2
  refine ⟨List.mem_range.2 hq, ?_⟩
  rw [Bool.and_eq_true, beq_iff_eq]
  exact ⟨rfl, List.contains_iff_mem.2 hA⟩

theorem stepB_inv {off : ℕ} (tab : Array (List ℕ)) :
    ∀ (B : List ℕ) (st : St), Inv off st → Inv off (B.foldl (stepB off tab) st) := by
  intro B
  induction B with
  | nil => exact fun st h => h
  | cons t B ih =>
    intro st h
    exact ih _ (foldl_add_inv _ st h)

/-- After the patches of a block have been added without failure, every row of every one of
these patches is a XOR of the pivots and outputs. -/
theorem stepB_fold {off : ℕ} (tab : Array (List ℕ)) :
    ∀ (B : List ℕ) (st : St), (B.foldl (stepB off tab) st).bad = false →
      st.bad = false ∧ (∀ a, Gens st a → Gens (B.foldl (stepB off tab) st) a) ∧
        ∀ t ∈ B, ∀ r ∈ tab.getD t [], Sp (Gens (B.foldl (stepB off tab) st)) r := by
  intro B
  induction B with
  | nil =>
    intro st hb
    exact ⟨hb, fun a ha => ha, fun t ht => absurd ht List.not_mem_nil⟩
  | cons t B ih =>
    intro st hb
    obtain ⟨h1, h2, h3⟩ := ih (stepB off tab st t) hb
    obtain ⟨h4, h5, h6⟩ := foldl_add (tab.getD t []) st h1
    refine ⟨h4, fun a ha => h2 a (h5 a ha), ?_⟩
    intro t' ht' r hr
    rcases List.mem_cons.1 ht' with ht' | ht'
    · rw [ht'] at hr
      exact Sp.mono h2 (h6 r hr)
    · exact h3 t' ht' r hr

end QEDVerify.Check29
