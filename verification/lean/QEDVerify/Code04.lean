/-
code4: the four-dimensional toric code (`torus.py`), for a general period.

Rule numbers (C4-R1 … C4-R13) refer to `verification/rules/BY_CODE.md`.

Model.  Vertices are `x : Fin 4 → R`, where `R` is a finite commutative ring with `1 ≠ 0`
(the program uses `R = ZMod L`, `L = 6`; statements that need the period to be cyclic take
the hypothesis `hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s`, and `L ≥ 3` appears as `1 + 1 ≠ 0`).
A qubit is a square face `(x, P)` with `P : Fin 6` the index of an unordered pair of axes in
the program's order `PAIRS = (01, 02, 03, 12, 13, 23)`.

* edge row  `E x i  = {(x, {i,j}), (x − e_j, {i,j}) : j ≠ i}`            (`torus.py:57–63`)
* cube row  `C y d  = {(y, T∖{a}), (y + e_a, T∖{a}) : a ∈ T}`, `T` = all axes but `d`
                                                                          (`torus.py:64–69`)
* duality   `dual (x, P) = (−x, complement of P)`                         (`torus.py:51–56`)

What is proved here:

* C4-R4  `E_orth_C`: every cube row is orthogonal to every edge row.  `torus.py` never
  tests this; its "dimension six" step needs it.  Proved for every `R` with `1 ≠ 0`
  (every `L ≥ 2`).
* C4-R5  `finrank_kerOf_eq_of_ranks`: `dim Z = dim B + 6` from the two ranks (hypotheses).
* C4-R6, R7, R8, R10: slice parities vanish on cubes; all `|R|²` parallel slices are
  pairwise disjoint and congruent modulo edge rows; planes are cycles with identity
  pairing and `|R|²` faces.
* C4-R9 + R10  `toric_lower_bound`: with `dim Z = dim B + 6`, every 2-cycle that is not a
  boundary has at least `|R|²` faces; `plane_isLogical`: the bound is attained.
* C4-R3  `map_dual_E`, `map_dual_C`, `toric_lower_bound_X`: the duality carries sector X
  onto sector Z.
* C4-R12, C4-R13: missing cube; no nonzero cycle below weight six (`L ≥ 3`).
* C4-R1: six distinct faces per row; the numbering `6·v + p` is a bijection (`enc`); the
  list `dual` (`dualN_val`) and the index arithmetic of `plus` / `minus` (`vnum_add_e`,
  `vnum_sub_e`).

Computed by the program, NOT re-proved here: the ranks of the edge rows and of the cube
rows (3885 and 3885 for `L = 6`, giving `7776 − 3885 − 3885 = 6`), and the row-set
identities between the input file and the model.  They enter as explicit hypotheses.
-/
import QEDVerify

set_option linter.unusedSectionVars false

namespace QEDVerify.Code04

open Finset

/-! ## 0. General facts about check lists

(The first few are also in `Code03.lean`; the two files do not import each other.) -/

section General

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem supp_indicator (s : Finset Q) : supp (indicator s) = s := by
  ext q
  rw [mem_supp]
  unfold indicator
  by_cases h : q ∈ s <;> simp [h]

theorem wt_indicator (s : Finset Q) : wt (indicator s) = s.card := by
  unfold wt
  rw [supp_indicator]

/-- `|s ∩ t|` modulo 2. -/
theorem parityOn_indicator (s t : Finset Q) :
    parityOn s (indicator t) = ((s ∩ t).card : ZMod 2) := by
  unfold parityOn indicator
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem parityOn_indicator_comm (s t : Finset Q) :
    parityOn s (indicator t) = parityOn t (indicator s) := by
  rw [parityOn_indicator, parityOn_indicator, Finset.inter_comm]

theorem parityOn_add (s : Finset Q) (u v : Q → ZMod 2) :
    parityOn s (u + v) = parityOn s u + parityOn s v := by
  unfold parityOn
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- The parity on a set, as a linear functional. -/
def parityL (s : Finset Q) : (Q → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := parityOn s
  map_add' := parityOn_add s
  map_smul' := by
    intro c v
    unfold parityOn
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem parityL_apply (s : Finset Q) (v : Q → ZMod 2) : parityL s v = parityOn s v := rfl

/-- A parity that vanishes on every row vanishes on the row space. -/
theorem parityOn_eq_zero_of_mem_rowSpace {ι : Type*} (H : ι → Finset Q) (s : Finset Q)
    (h : ∀ i, parityOn s (indicator (H i)) = 0) {v : Q → ZMod 2} (hv : v ∈ rowSpace H) :
    parityOn s v = 0 := by
  have h1 : rowSpace H ≤ LinearMap.ker (parityL s) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (h i)
  exact LinearMap.mem_ker.1 (h1 hv)

/-- The kernel depends only on the SET of rows (C4-R2). -/
theorem kerOf_eq_of_range_eq {ι κ : Type*} {H : ι → Finset Q} {H' : κ → Finset Q}
    (h : Set.range H = Set.range H') : kerOf H = kerOf H' := by
  ext v
  constructor
  · intro hv k
    have hk : H' k ∈ Set.range H := by rw [h]; exact Set.mem_range_self k
    obtain ⟨i, hi⟩ := hk
    rw [← hi]
    exact hv i
  · intro hv i
    have hi : H i ∈ Set.range H' := by rw [← h]; exact Set.mem_range_self i
    obtain ⟨k, hk⟩ := hi
    rw [← hk]
    exact hv k

theorem rowSpace_le_of_range_subset {ι κ : Type*} {H : ι → Finset Q} {H' : κ → Finset Q}
    (h : Set.range H ⊆ Set.range H') : rowSpace H ≤ rowSpace H' := by
  apply Submodule.span_le.2
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := h (Set.mem_range_self i)
  show indicator (H i) ∈ rowSpace H'
  rw [← hk]
  exact Submodule.subset_span ⟨k, rfl⟩

theorem rowSpace_le_of_mem {ι κ : Type*} {H : ι → Finset Q} {H' : κ → Finset Q}
    (h : ∀ k, indicator (H' k) ∈ rowSpace H) : rowSpace H' ≤ rowSpace H := by
  apply Submodule.span_le.2
  rintro _ ⟨k, rfl⟩
  exact h k

/-- The row space depends only on the set of rows (C4-R2). -/
theorem rowSpace_eq_of_range_eq {ι κ : Type*} {H : ι → Finset Q} {H' : κ → Finset Q}
    (h : Set.range H = Set.range H') : rowSpace H = rowSpace H' :=
  le_antisymm (rowSpace_le_of_range_subset (le_of_eq h))
    (rowSpace_le_of_range_subset (le_of_eq h.symm))

theorem rowSpace_eq_of_subset_of_mem {ι κ : Type*} {P : ι → Finset Q} {G : κ → Finset Q}
    (hsub : Set.range P ⊆ Set.range G) (hspan : ∀ k, indicator (G k) ∈ rowSpace P) :
    rowSpace P = rowSpace G :=
  le_antisymm (rowSpace_le_of_range_subset hsub) (rowSpace_le_of_mem hspan)

/-- **Missing generator (C4-R12).**  If the supplied rows `P` are among the generators `G`
and span a different space, some generator that is not supplied lies outside the supplied
span. -/
theorem exists_generator_not_mem {ι κ : Type*} {P : ι → Finset Q} {G : κ → Finset Q}
    (hsub : Set.range P ⊆ Set.range G) (hne : rowSpace P ≠ rowSpace G) :
    ∃ k, G k ∉ Set.range P ∧ indicator (G k) ∉ rowSpace P := by
  by_contra hcon
  apply hne
  apply rowSpace_eq_of_subset_of_mem hsub
  intro k
  by_contra hk
  apply hcon
  refine ⟨k, ?_, hk⟩
  rintro ⟨i, hi⟩
  apply hk
  rw [← hi]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- **C4-R5, rank–nullity.**  For a finite list of rows, `dim (kernel) + rank = n`. -/
theorem finrank_kerOf_add_finrank_rowSpace {ι : Type*} [Finite ι] (H : ι → Finset Q) :
    Module.finrank (ZMod 2) (kerOf H) + Module.finrank (ZMod 2) (rowSpace H)
      = Fintype.card Q := by
  let M : Matrix ι Q (ZMod 2) := Matrix.of fun i q => indicator (H i) q
  have hker : kerOf H = LinearMap.ker M.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      have h1 := h i
      rw [← dot_indicator] at h1
      exact h1
    · intro h i
      rw [← dot_indicator]
      exact congrFun h i
  have hrow : rowSpace H = Submodule.span (ZMod 2) (Set.range M.row) := rfl
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = M.rank := rfl
  rw [hker, hrow, ← Matrix.rank_eq_finrank_span_row, ← h2, add_comm, h1,
    Module.finrank_fintype_fun_eq_card]

/-- Elements of the span of even-weight rows have even weight. -/
theorem even_wt_of_mem_rowSpace {ι : Type*} (H : ι → Finset Q) (h : ∀ i, Even (H i).card)
    {v : Q → ZMod 2} (hv : v ∈ rowSpace H) : Even (wt v) := by
  have h1 : rowSpace H ≤ LinearMap.ker (parityL (univ : Finset Q)) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.2
    rw [parityL_apply, parityOn_indicator, Finset.univ_inter]
    exact ZMod.natCast_eq_zero_iff_even.2 (h i)
  have h2 : parityOn (univ : Finset Q) v = 0 := LinearMap.mem_ker.1 (h1 hv)
  unfold parityOn at h2
  rw [sum_eq_wt] at h2
  exact ZMod.natCast_eq_zero_iff_even.1 h2

/-! ### Relabelling the qubits -/

variable {Q' : Type*} [Fintype Q'] [DecidableEq Q']

/-- Move a vector along a bijection of the qubits (for a permutation: the shared
`permute`). -/
def relabel (e : Q ≃ Q') (v : Q → ZMod 2) : Q' → ZMod 2 := fun q => v (e.symm q)

@[simp] theorem relabel_relabel_symm (e : Q ≃ Q') (v : Q' → ZMod 2) :
    relabel e (relabel e.symm v) = v := by
  funext q; simp [relabel]

@[simp] theorem relabel_symm_relabel (e : Q ≃ Q') (v : Q → ZMod 2) :
    relabel e.symm (relabel e v) = v := by
  funext q; simp [relabel]

theorem parityOn_map_relabel (e : Q ≃ Q') (s : Finset Q) (v : Q → ZMod 2) :
    parityOn (s.map e.toEmbedding) (relabel e v) = parityOn s v := by
  unfold parityOn
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp [relabel]

theorem supp_relabel (e : Q ≃ Q') (v : Q → ZMod 2) :
    supp (relabel e v) = (supp v).map e.toEmbedding := by
  ext q
  rw [Finset.mem_map_equiv]
  simp [relabel]

theorem wt_relabel (e : Q ≃ Q') (v : Q → ZMod 2) : wt (relabel e v) = wt v := by
  unfold wt
  rw [supp_relabel, Finset.card_map]

theorem relabel_indicator (e : Q ≃ Q') (s : Finset Q) :
    relabel e (indicator s) = indicator (s.map e.toEmbedding) := by
  funext q
  simp only [relabel, indicator, Finset.mem_map_equiv]

theorem relabel_mem_kerOf {ι : Type*} (e : Q ≃ Q') (H : ι → Finset Q) (v : Q → ZMod 2) :
    relabel e v ∈ kerOf (fun i => (H i).map e.toEmbedding) ↔ v ∈ kerOf H := by
  constructor
  · intro h i
    have h1 : parityOn ((H i).map e.toEmbedding) (relabel e v) = 0 := h i
    rwa [parityOn_map_relabel] at h1
  · intro h i
    show parityOn ((H i).map e.toEmbedding) (relabel e v) = 0
    rw [parityOn_map_relabel]
    exact h i

theorem relabel_mem_rowSpace {ι : Type*} (e : Q ≃ Q') (H : ι → Finset Q) (v : Q → ZMod 2) :
    relabel e v ∈ rowSpace (fun i => (H i).map e.toEmbedding) ↔ v ∈ rowSpace H := by
  let L : (Q → ZMod 2) ≃ₗ[ZMod 2] (Q' → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hL : ∀ x, L x = relabel e x := fun x => rfl
  have hmap : rowSpace (fun i => (H i).map e.toEmbedding)
      = (rowSpace H).map (L : (Q → ZMod 2) →ₗ[ZMod 2] (Q' → ZMod 2)) := by
    unfold rowSpace
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨indicator (H i), ⟨i, rfl⟩, ?_⟩
      show L (indicator (H i)) = _
      rw [hL, relabel_indicator]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      show _ = L (indicator (H i))
      rw [hL, relabel_indicator]
  rw [hmap]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have h1 : L w = L v := hwv
    rw [← L.injective h1]
    exact hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- If a bound holds for the rows relabelled by a qubit permutation `σ`, it holds for the
original rows (C4-R3, first half). -/
theorem bound_of_relabelled {ι κ : Type*} (σ : Equiv.Perm Q) (checks : ι → Finset Q)
    (stabs : κ → Finset Q) (d : ℕ)
    (h : ∀ v, v ∈ kerOf (fun k => (checks k).map σ.toEmbedding) →
      v ∉ rowSpace (fun k => (stabs k).map σ.toEmbedding) → d ≤ wt v) :
    ∀ v, v ∈ kerOf checks → v ∉ rowSpace stabs → d ≤ wt v := by
  intro v hv hns
  have h1 := h (relabel σ v) ((relabel_mem_kerOf σ checks v).2 hv)
    (fun hc => hns ((relabel_mem_rowSpace σ stabs v).1 hc))
  rwa [wt_relabel] at h1

/-- A logical of the relabelled rows gives a logical of the same weight of the original
rows. -/
theorem exists_of_relabelled {ι κ : Type*} (σ : Equiv.Perm Q) (checks : ι → Finset Q)
    (stabs : κ → Finset Q) (d : ℕ)
    (h : ∃ v, v ∈ kerOf (fun k => (checks k).map σ.toEmbedding) ∧
      v ∉ rowSpace (fun k => (stabs k).map σ.toEmbedding) ∧ wt v = d) :
    ∃ v, v ∈ kerOf checks ∧ v ∉ rowSpace stabs ∧ wt v = d := by
  obtain ⟨v, hv, hns, hw⟩ := h
  refine ⟨relabel σ.symm v, ?_, ?_, ?_⟩
  · rw [← relabel_mem_kerOf σ checks, relabel_relabel_symm]
    exact hv
  · rw [← relabel_mem_rowSpace σ stabs, relabel_relabel_symm]
    exact hns
  · rw [wt_relabel]
    exact hw

/-- The rank of a list of rows does not depend on the numbering of the qubits. -/
theorem finrank_rowSpace_map {ι : Type*} (e : Q ≃ Q') (H : ι → Finset Q) :
    Module.finrank (ZMod 2) (rowSpace (fun i => (H i).map e.toEmbedding))
      = Module.finrank (ZMod 2) (rowSpace H) := by
  let L : (Q → ZMod 2) ≃ₗ[ZMod 2] (Q' → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hL : ∀ x, L x = relabel e x := fun x => rfl
  have hmap : rowSpace (fun i => (H i).map e.toEmbedding)
      = (rowSpace H).map (L : (Q → ZMod 2) →ₗ[ZMod 2] (Q' → ZMod 2)) := by
    unfold rowSpace
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨indicator (H i), ⟨i, rfl⟩, ?_⟩
      show L (indicator (H i)) = _
      rw [hL, relabel_indicator]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      show _ = L (indicator (H i))
      rw [hL, relabel_indicator]
  rw [hmap]
  exact LinearEquiv.finrank_map_eq L (rowSpace H)

/-- If the parity on `s` vanishes and `σ ∈ s` has `c σ ≠ 0`, some other element of `s` has
`c ≠ 0`. -/
theorem exists_other_of_parity_zero {c : Q → ZMod 2} {s : Finset Q} (hs : parityOn s c = 0)
    {σ : Q} (hσ : σ ∈ s) (hc : c σ ≠ 0) : ∃ τ ∈ s, τ ≠ σ ∧ c τ ≠ 0 := by
  by_contra hcon
  have h1 : parityOn s c = c σ := by
    unfold parityOn
    apply Finset.sum_eq_single_of_mem σ hσ
    intro τ hτ hne
    by_contra h
    exact hcon ⟨τ, hτ, hne, h⟩
  rw [hs] at h1
  exact hc h1.symm

/-- A sum over all ordered pairs of a symmetric function that vanishes on the diagonal is
zero in characteristic 2. -/
theorem sum_sum_eq_zero_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → ι → ZMod 2)
    (hs : ∀ j a, t j a = t a j) (hd : ∀ j, t j j = 0) : ∑ j, ∑ a, t j a = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p _
    show t p.1 p.2 + t p.2 p.1 = 0
    rw [hs p.2 p.1]
    exact zmod2_add_self _
  · intro p _ hne hswap
    apply hne
    have h1 : p.2 = p.1 := congrArg Prod.fst hswap
    show t p.1 p.2 = 0
    rw [h1]
    exact hd _
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    exact Prod.swap_swap p

theorem sum_filter_filter {ι : Type*} [Fintype ι] (p q : ι → Prop) [DecidablePred p]
    [DecidablePred q] (F : ι → ι → ZMod 2) :
    ∑ j ∈ univ.filter p, ∑ a ∈ univ.filter q, F j a
      = ∑ j, ∑ a, (if p j ∧ q a then F j a else 0) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_filter]
  by_cases hp : p j
  · simp [hp]
  · simp [hp]

end General

/-! ## 1. Axes and orientations (finite tables, checked by `decide`) -/

section Axes

/-- Index of the unordered pair `{i, j}` in `PAIRS = (01, 02, 03, 12, 13, 23)`
(`PAIR_INDEX[tuple(sorted((i, j)))]`, torus.py:10–12, 61); the value on the diagonal is
irrelevant. -/
def pr (i j : Fin 4) : Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] i j

/-- The complementary pair (the program's `opposite`, torus.py:51). -/
def opp (p : Fin 6) : Fin 6 := ![5, 4, 3, 2, 1, 0] p

/-- The smaller axis of the pair with index `p`. -/
def lo (p : Fin 6) : Fin 4 := ![0, 0, 0, 1, 1, 2] p

/-- The larger axis of the pair with index `p`. -/
def hi (p : Fin 6) : Fin 4 := ![1, 2, 3, 2, 3, 3] p

theorem pr_comm : ∀ i j : Fin 4, pr i j = pr j i := by decide

theorem pr_inj_right : ∀ i j j' : Fin 4, j ≠ i → j' ≠ i → pr i j = pr i j' → j = j' := by
  decide

theorem opp_opp : ∀ p : Fin 6, opp (opp p) = p := by decide

theorem opp_pr_inj : ∀ d a a' : Fin 4, a ≠ d → a' ≠ d → opp (pr d a) = opp (pr d a') → a = a' := by
  decide

theorem opp_eq_iff : ∀ p q : Fin 6, opp p = q ↔ p = opp q := by decide

/-- The pair `{i, j}` is the complement of `{d, a}` iff `{i, a}` is the complement of
`{d, j}` (both say that `i, j, d, a` are the four axes). -/
theorem match_symm : ∀ i d j a : Fin 4,
    (j ≠ i ∧ a ≠ d ∧ pr i j = opp (pr d a)) → (a ≠ i ∧ j ≠ d ∧ pr i a = opp (pr d j)) := by
  decide

theorem match_diag : ∀ i d j : Fin 4, ¬ (j ≠ i ∧ j ≠ d ∧ pr i j = opp (pr d j)) := by
  decide

/-- A cube that has faces of orientation `{a, b}` is displaced along a third axis. -/
theorem cube_axis : ∀ d a' a b : Fin 4,
    a' ≠ d → a ≠ b → opp (pr d a') = pr a b → a' ≠ a ∧ a' ≠ b := by
  decide

/-- An edge row has faces of orientation `{a, b}` only displaced along `a` or `b`. -/
theorem edge_axis : ∀ i j a b : Fin 4, j ≠ i → a ≠ b → pr i j = pr a b → j = a ∨ j = b := by
  decide

theorem pr_eq_pr : ∀ a b a' b' : Fin 4, a ≠ b → a' ≠ b' → pr a b = pr a' b' →
    (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  decide

/-- Two edges at a vertex in different directions `i ≠ j` lie on exactly one common
orientation, `{i, j}`. -/
theorem pr_two : ∀ i j j1 j2 : Fin 4, i ≠ j → j1 ≠ i → j2 ≠ j → pr i j1 = pr j j2 →
    j1 = j ∧ j2 = i := by
  decide

theorem opp_val : ∀ p : Fin 6, (opp p).val = 5 - p.val := by decide

theorem pr_lo_hi : ∀ p : Fin 6, pr (lo p) (hi p) = p := by decide

theorem lo_ne_hi : ∀ p : Fin 6, lo p ≠ hi p := by decide

theorem card_filter_ne : ∀ i : Fin 4, (univ.filter fun j : Fin 4 => j ≠ i).card = 3 := by
  decide

end Axes

/-! ## 2. The cell model -/

section Model

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- A qubit: the square face at vertex `x` with orientation `P`
(program index `6·v + p`). -/
abbrev Face (R : Type*) := (Fin 4 → R) × Fin 6

/-- The unit vector along axis `a`. -/
def e (a : Fin 4) : Fin 4 → R := Pi.single a 1

theorem e_same (a : Fin 4) : (e a : Fin 4 → R) a = 1 := by simp [e]

theorem e_ne {a k : Fin 4} (h : k ≠ a) : (e a : Fin 4 → R) k = 0 := by simp [e, h]

theorem e_ne_zero [Nontrivial R] (a : Fin 4) : (e a : Fin 4 → R) ≠ 0 := by
  intro h
  have h1 := congrFun h a
  rw [e_same] at h1
  exact one_ne_zero h1

/-- **Edge row** `E(x, i)`: the six faces containing the edge from `x` to `x + e_i`
(torus.py:57–63). -/
def E (x : Fin 4 → R) (i : Fin 4) : Finset (Face R) :=
  (univ.filter fun j => j ≠ i).biUnion fun j => {(x, pr i j), (x - e j, pr i j)}

/-- **Cube row** `C(y, d)`: the six faces of the unit cube at `y` spanned by the three axes
other than `d` (torus.py:64–69; the pair of the faces displaced along `a` is the complement
of `{d, a}`). -/
def C (y : Fin 4 → R) (d : Fin 4) : Finset (Face R) :=
  (univ.filter fun a => a ≠ d).biUnion fun a =>
    {(y, opp (pr d a)), (y + e a, opp (pr d a))}

/-- The edge rows as a family. -/
def Erow (p : (Fin 4 → R) × Fin 4) : Finset (Face R) := E p.1 p.2

/-- The cube rows as a family. -/
def Crow (p : (Fin 4 → R) × Fin 4) : Finset (Face R) := C p.1 p.2

theorem mem_E {x : Fin 4 → R} {i : Fin 4} {z : Fin 4 → R} {P : Fin 6} :
    (z, P) ∈ E x i ↔ ∃ j, j ≠ i ∧ P = pr i j ∧ (z = x ∨ z = x - e j) := by
  unfold E
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact ⟨j, hj, h.2, Or.inl h.1⟩
    · exact ⟨j, hj, h.2, Or.inr h.1⟩
  · rintro ⟨j, hj, hP, h | h⟩
    · exact ⟨j, hj, Or.inl ⟨h, hP⟩⟩
    · exact ⟨j, hj, Or.inr ⟨h, hP⟩⟩

theorem mem_C {y : Fin 4 → R} {d : Fin 4} {z : Fin 4 → R} {P : Fin 6} :
    (z, P) ∈ C y d ↔ ∃ a, a ≠ d ∧ P = opp (pr d a) ∧ (z = y ∨ z = y + e a) := by
  unfold C
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, h | h⟩
    · exact ⟨a, ha, h.2, Or.inl h.1⟩
    · exact ⟨a, ha, h.2, Or.inr h.1⟩
  · rintro ⟨a, ha, hP, h | h⟩
    · exact ⟨a, ha, Or.inl ⟨h, hP⟩⟩
    · exact ⟨a, ha, Or.inr ⟨h, hP⟩⟩

theorem E_pairwiseDisjoint (x : Fin 4 → R) (i : Fin 4) :
    ((univ.filter fun j => j ≠ i : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun j => ({(x, pr i j), (x - e j, pr i j)} : Finset (Face R))) := by
  intro j hj j' hj' hne
  show Disjoint ({(x, pr i j), (x - e j, pr i j)} : Finset (Face R))
    {(x, pr i j'), (x - e j', pr i j')}
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
  have h1 : q.2 = pr i j := by rcases hq with rfl | rfl <;> rfl
  have h2 : q.2 = pr i j' := by rcases hq' with rfl | rfl <;> rfl
  exact hne (pr_inj_right i j j' (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
    (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).2 (h1.symm.trans h2))

theorem C_pairwiseDisjoint (y : Fin 4 → R) (d : Fin 4) :
    ((univ.filter fun a => a ≠ d : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun a => ({(y, opp (pr d a)), (y + e a, opp (pr d a))} : Finset (Face R))) := by
  intro a ha a' ha' hne
  show Disjoint ({(y, opp (pr d a)), (y + e a, opp (pr d a))} : Finset (Face R))
    {(y, opp (pr d a')), (y + e a', opp (pr d a'))}
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
  have h1 : q.2 = opp (pr d a) := by rcases hq with rfl | rfl <;> rfl
  have h2 : q.2 = opp (pr d a') := by rcases hq' with rfl | rfl <;> rfl
  exact hne (opp_pr_inj d a a' (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    (Finset.mem_filter.1 (Finset.mem_coe.1 ha')).2 (h1.symm.trans h2))

theorem face_ne_sub [Nontrivial R] (x : Fin 4 → R) (j : Fin 4) (P : Fin 6) :
    ((x, P) : Face R) ≠ (x - e j, P) := by
  intro h
  have h1 : x = x - e j := (Prod.mk.inj h).1
  apply e_ne_zero (R := R) j
  have h2 : x - e j = x - 0 := by rw [sub_zero]; exact h1.symm
  exact sub_right_injective h2

theorem face_ne_add [Nontrivial R] (y : Fin 4 → R) (a : Fin 4) (P : Fin 6) :
    ((y, P) : Face R) ≠ (y + e a, P) := by
  intro h
  have h1 : y = y + e a := (Prod.mk.inj h).1
  apply e_ne_zero (R := R) a
  have h2 : y + e a = y + 0 := by rw [add_zero]; exact h1.symm
  exact add_left_cancel h2

/-- The sum of a function over an edge row. -/
theorem sum_E [Nontrivial R] (x : Fin 4 → R) (i : Fin 4) (c : Face R → ZMod 2) :
    ∑ q ∈ E x i, c q
      = ∑ j ∈ univ.filter (fun j => j ≠ i), (c (x, pr i j) + c (x - e j, pr i j)) := by
  unfold E
  rw [Finset.sum_biUnion (E_pairwiseDisjoint x i)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_pair (face_ne_sub x j _)]

/-- The sum of a function over a cube row. -/
theorem sum_C [Nontrivial R] (y : Fin 4 → R) (d : Fin 4) (c : Face R → ZMod 2) :
    ∑ q ∈ C y d, c q
      = ∑ a ∈ univ.filter (fun a => a ≠ d),
          (c (y, opp (pr d a)) + c (y + e a, opp (pr d a))) := by
  unfold C
  rw [Finset.sum_biUnion (C_pairwiseDisjoint y d)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_pair (face_ne_add y a _)]

/-- **C4-R1.**  An edge row has six distinct faces (period ≥ 2). -/
theorem card_E [Nontrivial R] (x : Fin 4 → R) (i : Fin 4) : (E x i).card = 6 := by
  unfold E
  rw [Finset.card_biUnion (E_pairwiseDisjoint x i)]
  have h : ∀ j ∈ univ.filter (fun j : Fin 4 => j ≠ i),
      ({(x, pr i j), (x - e j, pr i j)} : Finset (Face R)).card = 2 :=
    fun j _ => Finset.card_pair (face_ne_sub x j _)
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_filter_ne]
  rfl

/-- **C4-R1.**  A cube row has six distinct faces (period ≥ 2). -/
theorem card_C [Nontrivial R] (y : Fin 4 → R) (d : Fin 4) : (C y d).card = 6 := by
  unfold C
  rw [Finset.card_biUnion (C_pairwiseDisjoint y d)]
  have h : ∀ a ∈ univ.filter (fun a : Fin 4 => a ≠ d),
      ({(y, opp (pr d a)), (y + e a, opp (pr d a))} : Finset (Face R)).card = 2 :=
    fun a _ => Finset.card_pair (face_ne_add y a _)
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_filter_ne]
  rfl

/-! ### C4-R4: cube rows are orthogonal to edge rows -/

/-- Kronecker delta with values in `ZMod 2`. -/
def dl {α : Type*} [DecidableEq α] (a b : α) : ZMod 2 := if a = b then 1 else 0

theorem dl_congr {α β : Type*} [DecidableEq α] [DecidableEq β] {a b : α} {c d : β}
    (h : a = b ↔ c = d) : dl a b = dl c d := by
  unfold dl
  exact if_congr h rfl rfl

theorem ite_pair (z z' : Fin 4 → R) (P P' : Fin 6) :
    (if ((z, P) : Face R) = (z', P') then (1 : ZMod 2) else 0) = if P = P' then dl z z' else 0 := by
  unfold dl
  by_cases hP : P = P'
  · subst hP
    simp
  · simp [hP]

/-- The four vertex coincidences between the two faces of an edge row displaced along `j`
and the two faces of a cube row displaced along `a`. -/
def Wv (x y : Fin 4 → R) (j a : Fin 4) : ZMod 2 :=
  dl x y + dl x (y + e a) + dl (x - e j) y + dl (x - e j) (y + e a)

theorem Wv_symm (x y : Fin 4 → R) (j a : Fin 4) : Wv x y j a = Wv x y a j := by
  have h1 : dl (x - e j) y = dl x (y + e j) := dl_congr sub_eq_iff_eq_add
  have h2 : dl (x - e a) y = dl x (y + e a) := dl_congr sub_eq_iff_eq_add
  have h3 : dl (x - e j) (y + e a) = dl x (y + e a + e j) := dl_congr sub_eq_iff_eq_add
  have h4 : dl (x - e a) (y + e j) = dl x (y + e a + e j) := by
    rw [add_right_comm]
    exact dl_congr sub_eq_iff_eq_add
  unfold Wv
  rw [h1, h2, h3, h4]
  ring

/-- The indicator of a cube row as a sum of deltas. -/
theorem indicator_C [Nontrivial R] (y : Fin 4 → R) (d : Fin 4) (q : Face R) :
    indicator (C y d) q = ∑ a ∈ univ.filter (fun a => a ≠ d),
      ((if q = (y, opp (pr d a)) then (1 : ZMod 2) else 0)
        + (if q = (y + e a, opp (pr d a)) then (1 : ZMod 2) else 0)) := by
  have h := sum_C y d (fun q' => if q = q' then (1 : ZMod 2) else 0)
  rw [Finset.sum_ite_eq] at h
  exact h

/-- **C4-R4 (∂∂ = 0).**  Every cube row meets every edge row in an even number of faces.
`torus.py` does not test this; it is needed to read `n − rank E − rank C` as `dim Z/B`. -/
theorem E_orth_C [Nontrivial R] (x y : Fin 4 → R) (i d : Fin 4) :
    parityOn (E x i) (indicator (C y d)) = 0 := by
  unfold parityOn
  rw [sum_E]
  have h1 : ∀ j, indicator (C y d) (x, pr i j) + indicator (C y d) (x - e j, pr i j)
      = ∑ a ∈ univ.filter (fun a => a ≠ d),
          (if pr i j = opp (pr d a) then Wv x y j a else 0) := by
    intro j
    rw [indicator_C, indicator_C, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [ite_pair, ite_pair, ite_pair, ite_pair]
    by_cases hP : pr i j = opp (pr d a)
    · simp only [hP, ↓reduceIte, Wv]
      ring
    · simp [hP]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), sum_filter_filter]
  apply sum_sum_eq_zero_of_symm
  · intro j a
    by_cases hm : j ≠ i ∧ a ≠ d ∧ pr i j = opp (pr d a)
    · have hm' := match_symm i d j a hm
      rw [ite_eq_left ⟨hm.1, hm.2.1⟩, ite_eq_left hm.2.2, ite_eq_left ⟨hm'.1, hm'.2.1⟩,
        ite_eq_left hm'.2.2]
      exact Wv_symm x y j a
    · have hm' : ¬ (a ≠ i ∧ j ≠ d ∧ pr i a = opp (pr d j)) :=
        fun h => hm (match_symm i d a j h)
      have e1 : (if j ≠ i ∧ a ≠ d then (if pr i j = opp (pr d a) then Wv x y j a else 0) else 0)
          = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1.1, h1.2, h2⟩ hm
        · rfl
        · rfl
      have e2 : (if a ≠ i ∧ j ≠ d then (if pr i a = opp (pr d j) then Wv x y a j else 0) else 0)
          = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1.1, h1.2, h2⟩ hm'
        · rfl
        · rfl
      rw [e1, e2]
  · intro j
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, h1.2, h2⟩ (match_diag i d j)
    · rfl
    · rfl

/-- C4-R4 as the commutation condition `hx · hzᵀ = 0` of the model. -/
theorem Erow_comm_Crow [Nontrivial R] (p p' : (Fin 4 → R) × Fin 4) :
    parityOn (Erow p) (indicator (Crow p')) = 0 :=
  E_orth_C p.1 p'.1 p.2 p'.2

/-- **C4-R4: `B ⊆ Z`.** -/
theorem rowSpace_Crow_le_kerOf_Erow [Nontrivial R] :
    rowSpace (Crow (R := R)) ≤ kerOf (Erow (R := R)) := by
  apply Submodule.span_le.2
  rintro _ ⟨p', rfl⟩ p
  exact Erow_comm_Crow p p'

/-! ### Slices (C4-R6, C4-R7, C4-R10) -/

/-- The vertices with `x_a = s` and `x_b = t`. -/
def V (a b : Fin 4) (s t : R) : Finset (Fin 4 → R) := univ.filter fun x => x a = s ∧ x b = t

/-- **Slice** `D_{ab}(s, t)`: the faces of orientation `{a, b}` at vertices with `x_a = s`,
`x_b = t` (torus.py:91, 94–96).  The reviewer's `D_P(s,t)` is `slice (lo P) (hi P) s t`. -/
def slice (a b : Fin 4) (s t : R) : Finset (Face R) := (V a b s t).image fun x => (x, pr a b)

theorem mem_slice {a b : Fin 4} {s t : R} {z : Fin 4 → R} {P : Fin 6} :
    ((z, P) : Face R) ∈ slice a b s t ↔ P = pr a b ∧ z a = s ∧ z b = t := by
  unfold slice V
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, h⟩
    exact ⟨z, h, rfl, rfl⟩

theorem parityOn_slice (a b : Fin 4) (s t : R) (c : Face R → ZMod 2) :
    parityOn (slice a b s t) c = ∑ x ∈ V a b s t, c (x, pr a b) := by
  unfold parityOn slice
  rw [Finset.sum_image]
  intro x _ y _ h
  exact (Prod.mk.inj h).1

theorem slice_swap (a b : Fin 4) (s t : R) : slice b a t s = slice a b s t := by
  ext ⟨z, P⟩
  rw [mem_slice, mem_slice, pr_comm b a]
  tauto

theorem sum_V_shift (a b : Fin 4) (s t : R) (w : Fin 4 → R) (F : (Fin 4 → R) → ZMod 2) :
    ∑ x ∈ V a b s t, F (x - w) = ∑ x ∈ V a b (s - w a) (t - w b), F x := by
  refine Finset.sum_equiv (Equiv.subRight w) ?_ ?_
  · intro x
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply,
      Pi.sub_apply, sub_left_inj]
  · intro x _
    rfl

/-- **C4-R7, the explicit certificate.**  Summing the edge rows `E(x, b)` over the vertices
of the slice `(s, t)` gives `D(s,t) + D(s−1,t)`; hence a cycle has the same parity on both. -/
theorem parity_slice_shift [Nontrivial R] {a b : Fin 4} (hab : a ≠ b) (s t : R)
    {c : Face R → ZMod 2} (hc : c ∈ kerOf (Erow (R := R))) :
    parityOn (slice a b s t) c = parityOn (slice a b (s - 1) t) c := by
  have h0 : ∑ x ∈ V a b s t, parityOn (E x b) c = 0 :=
    Finset.sum_eq_zero (fun x _ => hc (x, b))
  have h1 : ∀ x, parityOn (E x b) c
      = ∑ j ∈ univ.filter (fun j => j ≠ b), (c (x, pr b j) + c (x - e j, pr b j)) :=
    fun x => sum_E x b c
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm] at h0
  have h2 : ∑ j ∈ univ.filter (fun j => j ≠ b),
        ∑ x ∈ V a b s t, (c (x, pr b j) + c (x - e j, pr b j))
      = ∑ x ∈ V a b s t, (c (x, pr b a) + c (x - e a, pr b a)) := by
    apply Finset.sum_eq_single_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)
    intro j hj hja
    have hjb : j ≠ b := (Finset.mem_filter.1 hj).2
    have hs := sum_V_shift a b s t (e j) (fun x => c (x, pr b j))
    rw [e_ne (Ne.symm hja), e_ne (Ne.symm hjb), sub_zero, sub_zero] at hs
    rw [Finset.sum_add_distrib, hs]
    exact zmod2_add_self _
  have hs := sum_V_shift a b s t (e a) (fun x => c (x, pr b a))
  rw [e_same, e_ne (Ne.symm hab), sub_zero] at hs
  rw [h2, Finset.sum_add_distrib, hs] at h0
  rw [parityOn_slice, parityOn_slice, pr_comm a b]
  exact zmod2_eq_of_add_eq_zero h0

/-- The same in the second coordinate: `D(s,t)` and `D(s,t−1)`. -/
theorem parity_slice_shift' [Nontrivial R] {a b : Fin 4} (hab : a ≠ b) (s t : R)
    {c : Face R → ZMod 2} (hc : c ∈ kerOf (Erow (R := R))) :
    parityOn (slice a b s t) c = parityOn (slice a b s (t - 1)) c := by
  rw [← slice_swap a b s t, ← slice_swap a b s (t - 1)]
  exact parity_slice_shift (Ne.symm hab) t s hc

/-- **C4-R7.**  On a cycle, all parallel slices have the same parity.  `hgen` says that the
period is cyclic (`R = ZMod L`): every residue is reached from 0 by adding 1. -/
theorem parity_slice_const [Nontrivial R] (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    {a b : Fin 4} (hab : a ≠ b) {c : Face R → ZMod 2} (hc : c ∈ kerOf (Erow (R := R)))
    (s t : R) : parityOn (slice a b s t) c = parityOn (slice a b 0 0) c := by
  have hA : ∀ n : ℕ, ∀ t : R,
      parityOn (slice a b (n : R) t) c = parityOn (slice a b 0 t) c := by
    intro n
    induction n with
    | zero =>
      intro t
      rw [Nat.cast_zero]
    | succ n ih =>
      intro t
      rw [Nat.cast_succ, parity_slice_shift hab ((n : R) + 1) t hc, add_sub_cancel_right]
      exact ih t
  have hB : ∀ m : ℕ, ∀ s : R,
      parityOn (slice a b s (m : R)) c = parityOn (slice a b s 0) c := by
    intro m
    induction m with
    | zero =>
      intro s
      rw [Nat.cast_zero]
    | succ m ih =>
      intro s
      rw [Nat.cast_succ, parity_slice_shift' hab s ((m : R) + 1) hc, add_sub_cancel_right]
      exact ih s
  obtain ⟨n, rfl⟩ := hgen s
  obtain ⟨m, rfl⟩ := hgen t
  rw [hA n, hB m]

/-- **C4-R10, disjointness.**  Slices of one orientation with different `(s, t)` are
disjoint. -/
theorem slice_disjoint (a b : Fin 4) {p p' : R × R} (h : p ≠ p') :
    Disjoint (slice a b p.1 p.2) (slice a b p'.1 p'.2) := by
  rw [Finset.disjoint_left]
  rintro ⟨z, P⟩ hq hq'
  rw [mem_slice] at hq hq'
  apply h
  exact Prod.ext (hq.2.1.symm.trans hq'.2.1) (hq.2.2.symm.trans hq'.2.2)

/-- **C4-R6.**  Every slice meets every cube row in an even number of faces (0 or 2). -/
theorem parityOn_slice_indicator_C [Nontrivial R] {a b : Fin 4} (hab : a ≠ b) (s t : R)
    (y : Fin 4 → R) (d : Fin 4) : parityOn (slice a b s t) (indicator (C y d)) = 0 := by
  rw [parityOn_indicator_comm]
  unfold parityOn
  rw [sum_C]
  apply Finset.sum_eq_zero
  intro a' ha'
  have had : a' ≠ d := (Finset.mem_filter.1 ha').2
  have key : ((y, opp (pr d a')) : Face R) ∈ slice a b s t ↔
      ((y + e a', opp (pr d a')) : Face R) ∈ slice a b s t := by
    rw [mem_slice, mem_slice]
    constructor
    · rintro ⟨hP, h1, h2⟩
      obtain ⟨n1, n2⟩ := cube_axis d a' a b had hab hP
      refine ⟨hP, ?_, ?_⟩
      · rw [Pi.add_apply, e_ne (Ne.symm n1), add_zero]
        exact h1
      · rw [Pi.add_apply, e_ne (Ne.symm n2), add_zero]
        exact h2
    · rintro ⟨hP, h1, h2⟩
      obtain ⟨n1, n2⟩ := cube_axis d a' a b had hab hP
      rw [Pi.add_apply, e_ne (Ne.symm n1), add_zero] at h1
      rw [Pi.add_apply, e_ne (Ne.symm n2), add_zero] at h2
      exact ⟨hP, h1, h2⟩
  unfold indicator
  by_cases hm : ((y, opp (pr d a')) : Face R) ∈ slice a b s t
  · rw [ite_eq_left hm, ite_eq_left (key.1 hm)]
    exact zmod2_add_self 1
  · rw [ite_eq_right hm, ite_eq_right (fun h => hm (key.2 h))]
    exact add_zero 0

/-- C4-R6 for the whole boundary space: slice parities vanish on `B`. -/
theorem parityOn_slice_eq_zero_of_mem_rowSpace [Nontrivial R] {a b : Fin 4} (hab : a ≠ b)
    (s t : R) {v : Face R → ZMod 2} (hv : v ∈ rowSpace (Crow (R := R))) :
    parityOn (slice a b s t) v = 0 :=
  parityOn_eq_zero_of_mem_rowSpace Crow _
    (fun p => parityOn_slice_indicator_C hab s t p.1 p.2) hv

/-! ### Planes (C4-R8) -/

/-- The vertices with `x_k = 0` for every axis `k` outside `{a, b}`. -/
def Vp (a b : Fin 4) : Finset (Fin 4 → R) :=
  univ.filter fun x => ∀ k, k ≠ a → k ≠ b → x k = 0

/-- **Plane** `Π_{ab}`: the faces of orientation `{a, b}` in the coordinate plane through
the origin (torus.py:92, 97–98). -/
def plane (a b : Fin 4) : Finset (Face R) := (Vp a b).image fun x => (x, pr a b)

theorem mem_plane {a b : Fin 4} {z : Fin 4 → R} {P : Fin 6} :
    ((z, P) : Face R) ∈ plane a b ↔ P = pr a b ∧ ∀ k, k ≠ a → k ≠ b → z k = 0 := by
  unfold plane Vp
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, h⟩
    exact ⟨z, h, rfl, rfl⟩

/-- **C4-R8, first part.**  Every coordinate plane is a cycle. -/
theorem plane_mem_kerOf [Nontrivial R] {a b : Fin 4} (hab : a ≠ b) :
    indicator (plane (R := R) a b) ∈ kerOf (Erow (R := R)) := by
  rintro ⟨x, i⟩
  show parityOn (E x i) (indicator (plane a b)) = 0
  unfold parityOn
  rw [sum_E]
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j ≠ i := (Finset.mem_filter.1 hj).2
  have key : ((x, pr i j) : Face R) ∈ plane a b ↔ ((x - e j, pr i j) : Face R) ∈ plane a b := by
    rw [mem_plane, mem_plane]
    constructor
    · rintro ⟨hP, h⟩
      refine ⟨hP, fun k hka hkb => ?_⟩
      have hkj : k ≠ j := by
        rcases edge_axis i j a b hji hab hP with h1 | h1
        · rw [h1]; exact hka
        · rw [h1]; exact hkb
      rw [Pi.sub_apply, e_ne hkj, sub_zero]
      exact h k hka hkb
    · rintro ⟨hP, h⟩
      refine ⟨hP, fun k hka hkb => ?_⟩
      have hkj : k ≠ j := by
        rcases edge_axis i j a b hji hab hP with h1 | h1
        · rw [h1]; exact hka
        · rw [h1]; exact hkb
      have h2 := h k hka hkb
      rw [Pi.sub_apply, e_ne hkj, sub_zero] at h2
      exact h2
  unfold indicator
  by_cases hm : ((x, pr i j) : Face R) ∈ plane a b
  · rw [ite_eq_left hm, ite_eq_left (key.1 hm)]
    exact zmod2_add_self 1
  · rw [ite_eq_right hm, ite_eq_right (fun h => hm (key.2 h))]
    exact add_zero 0

/-- **C4-R8, the pairing.**  The plane `Π_{a'b'}` meets the detector slice `D_{ab}(0,0)` in
the single face `(0, {a,b})` if the orientations agree and not at all otherwise. -/
theorem parityOn_slice_plane {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b') :
    parityOn (slice (R := R) a b 0 0) (indicator (plane a' b'))
      = if pr a b = pr a' b' then 1 else 0 := by
  rw [parityOn_indicator]
  by_cases hP : pr a b = pr a' b'
  · rw [ite_eq_left hP]
    have h : slice (R := R) a b 0 0 ∩ plane a' b' = {((0 : Fin 4 → R), pr a b)} := by
      ext ⟨z, P⟩
      rw [Finset.mem_inter, mem_slice, mem_plane, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hP1, h1, h2⟩, _, h3⟩
        refine ⟨?_, hP1⟩
        funext k
        by_cases hka : k = a
        · rw [hka]
          exact h1
        · by_cases hkb : k = b
          · rw [hkb]
            exact h2
          · rcases pr_eq_pr a b a' b' hab hab' hP with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact h3 k (by rw [e1]; exact hka) (by rw [e2]; exact hkb)
            · exact h3 k (by rw [e1]; exact hkb) (by rw [e2]; exact hka)
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨rfl, rfl, rfl⟩, hP, fun _ _ _ => rfl⟩
    rw [h, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right hP]
    have h : slice (R := R) a b 0 0 ∩ plane a' b' = ∅ := by
      ext ⟨z, P⟩
      rw [Finset.mem_inter, mem_slice, mem_plane]
      constructor
      · rintro ⟨⟨hP1, _⟩, hP2, _⟩
        exact absurd (hP1.symm.trans hP2) hP
      · intro h
        exact absurd h (Finset.notMem_empty _)
    rw [h, Finset.card_empty, Nat.cast_zero]

/-- The vertex with coordinates `(s, t)` on the axes `a, b` and 0 elsewhere. -/
def vec (a b : Fin 4) (st : R × R) : Fin 4 → R :=
  fun k => if k = a then st.1 else if k = b then st.2 else 0

theorem Vp_eq_image (a b : Fin 4) : Vp (R := R) a b = univ.image (vec a b) := by
  ext x
  rw [Vp, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨(x a, x b), Finset.mem_univ _, ?_⟩
    funext k
    unfold vec
    by_cases hka : k = a
    · rw [ite_eq_left hka, hka]
    · by_cases hkb : k = b
      · rw [ite_eq_right hka, ite_eq_left hkb, hkb]
      · rw [ite_eq_right hka, ite_eq_right hkb]
        exact (h k hka hkb).symm
  · rintro ⟨st, _, rfl⟩
    refine ⟨Finset.mem_univ _, fun k hka hkb => ?_⟩
    unfold vec
    rw [ite_eq_right hka, ite_eq_right hkb]

theorem vec_injective {a b : Fin 4} (hab : a ≠ b) : Function.Injective (vec (R := R) a b) := by
  intro st st' h
  have h1 := congrFun h a
  have h2 := congrFun h b
  unfold vec at h1 h2
  rw [ite_eq_left rfl, ite_eq_left rfl] at h1
  rw [ite_eq_right (Ne.symm hab), ite_eq_left rfl, ite_eq_right (Ne.symm hab), ite_eq_left rfl]
    at h2
  exact Prod.ext h1 h2

/-- **C4-R8, the size.**  A coordinate plane has `|R|²` faces (`L²`). -/
theorem card_plane {a b : Fin 4} (hab : a ≠ b) :
    (plane (R := R) a b).card = Fintype.card R ^ 2 := by
  unfold plane
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Vp_eq_image,
    Finset.card_image_of_injective _ (vec_injective hab), Finset.card_univ, Fintype.card_prod, sq]

/-! ### C4-R5, C4-R9, C4-R10: the lower bound -/

theorem card_face : Fintype.card (Face R) = Fintype.card R ^ 4 * 6 := by
  simp [Fintype.card_prod]

/-- **C4-R5.**  `dim Z = dim B + 6` follows from the two ranks.  The ranks `rE`, `rC`
(3885 and 3885 for `L = 6`) are computed by the program (torus.py:81–86) and are
hypotheses here; the arithmetic `n = rE + rC + 6` is `hn`. -/
theorem finrank_kerOf_eq_of_ranks (rE rC : ℕ)
    (hE : Module.finrank (ZMod 2) (rowSpace (Erow (R := R))) = rE)
    (hC : Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) = rC)
    (hn : Fintype.card R ^ 4 * 6 = rE + rC + 6) :
    Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6 := by
  have h := finrank_kerOf_add_finrank_rowSpace (Erow (R := R))
  rw [card_face] at h
  omega

/-- Sector Z of the model: cycles `Z = ker(edge rows)`, boundaries `B = span(cube rows)`.
That this is a sector at all (`B ⊆ Z`) is C4-R4. -/
def toricSector [Nontrivial R] : Sector (Face R) :=
  Sector.ofChecks (Erow (R := R)) (Crow (R := R)) Erow_comm_Crow

/-- **C4-R9.**  Given `dim Z = dim B + 6`, a cycle on which all six detector parities
vanish is a boundary. -/
theorem mem_rowSpace_of_parities_vanish [Nontrivial R]
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6)
    {v : Face R → ZMod 2} (hv : v ∈ kerOf (Erow (R := R)))
    (h0 : ∀ P : Fin 6, parityOn (slice (R := R) (lo P) (hi P) 0 0) v = 0) :
    v ∈ rowSpace (Crow (R := R)) :=
  mem_S_of_functionals_vanish (toricSector (R := R))
    (fun P => parityL (slice (lo P) (hi P) 0 0))
    (fun P _ hs => parityOn_slice_eq_zero_of_mem_rowSpace (lo_ne_hi P) 0 0 hs)
    (fun P => indicator (plane (lo P) (hi P)))
    (fun P => plane_mem_kerOf (lo_ne_hi P))
    (fun P Q => by
      show parityOn (slice (lo P) (hi P) 0 0) (indicator (plane (lo Q) (hi Q))) = _
      rw [parityOn_slice_plane (lo_ne_hi P) (lo_ne_hi Q), pr_lo_hi, pr_lo_hi])
    hdim hv h0

/-- **C4-R7 + C4-R10 (fibre-parity chain).**  A cycle with odd parity on one slice has at
least `|R|²` faces. -/
theorem card_sq_le_wt_of_odd_slice [Nontrivial R] (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    {a b : Fin 4} (hab : a ≠ b) {v : Face R → ZMod 2} (hv : v ∈ kerOf (Erow (R := R)))
    (hodd : parityOn (slice a b 0 0) v = 1) : Fintype.card R ^ 2 ≤ wt v := by
  have hcong : ∀ p p' : R × R, IsCheck (kerOf (Erow (R := R)))
      (indicator (slice a b p.1 p.2) + indicator (slice a b p'.1 p'.2)) := by
    intro p p' w hw
    rw [dot_add_left, dot_indicator, dot_indicator, parity_slice_const hgen hab hw p.1 p.2,
      parity_slice_const hgen hab hw p'.1 p'.2]
    exact zmod2_add_self _
  have h := card_le_wt_of_fibres (fun p : R × R => slice a b p.1 p.2)
    (fun p p' hne => slice_disjoint a b hne) hcong hv (0, 0) hodd
  rwa [Fintype.card_prod, ← sq] at h

/-- **Lower bound, sector Z of the model (C4-R4 … C4-R10).**  If `dim Z = dim B + 6`
(computed by the program from two ranks), every cycle that is not a boundary has at least
`|R|²` faces.  For `R = ZMod L` this is `L²`. -/
theorem toric_lower_bound [Nontrivial R] (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6)
    {v : Face R → ZMod 2} (hv : v ∈ kerOf (Erow (R := R)))
    (hns : v ∉ rowSpace (Crow (R := R))) : Fintype.card R ^ 2 ≤ wt v := by
  have hex : ∃ P : Fin 6, parityOn (slice (R := R) (lo P) (hi P) 0 0) v ≠ 0 := by
    by_contra hcon
    apply hns
    apply mem_rowSpace_of_parities_vanish hdim hv
    intro P
    by_contra h
    exact hcon ⟨P, h⟩
  obtain ⟨P, hP⟩ := hex
  exact card_sq_le_wt_of_odd_slice hgen (lo_ne_hi P) hv (zmod2_ne_zero.1 hP)

/-- **Attainment (C4-R8, C4-R11).**  Every coordinate plane is a cycle, is not a boundary,
and has `|R|²` faces.  No rank is needed for this. -/
theorem plane_isLogical [Nontrivial R] {a b : Fin 4} (hab : a ≠ b) :
    indicator (plane (R := R) a b) ∈ kerOf (Erow (R := R)) ∧
      indicator (plane (R := R) a b) ∉ rowSpace (Crow (R := R)) ∧
      wt (indicator (plane (R := R) a b)) = Fintype.card R ^ 2 := by
  refine ⟨plane_mem_kerOf hab, ?_, by rw [wt_indicator, card_plane hab]⟩
  intro h
  have h1 := parityOn_slice_eq_zero_of_mem_rowSpace hab (0 : R) 0 h
  rw [parityOn_slice_plane hab hab, ite_eq_left rfl] at h1
  exact one_ne_zero h1

/-! ### C4-R3: duality -/

/-- The duality `Δ(x, P) = (−x, complement of P)` (torus.py:51, 55–56). -/
def dual : Equiv.Perm (Face R) where
  toFun q := (-q.1, opp q.2)
  invFun q := (-q.1, opp q.2)
  left_inv := by
    intro q
    simp [opp_opp]
  right_inv := by
    intro q
    simp [opp_opp]

/-- **C4-R3.**  `Δ(E(x, i)) = C(−x, i)`: the dual of an edge row is the cube row at `−x`
spanned by the three axes other than `i`. -/
theorem map_dual_E (x : Fin 4 → R) (i : Fin 4) :
    (E x i).map (dual (R := R)).toEmbedding = C (-x) i := by
  ext ⟨z, P⟩
  rw [Finset.mem_map_equiv]
  show ((-z, opp P) : Face R) ∈ E x i ↔ _
  rw [mem_E, mem_C]
  constructor
  · rintro ⟨j, hj, hP, h⟩
    refine ⟨j, hj, (opp_eq_iff P (pr i j)).1 hP, ?_⟩
    rcases h with h | h
    · left
      rw [← h, neg_neg]
    · right
      rw [← neg_neg z, h]
      abel
  · rintro ⟨j, hj, hP, h⟩
    refine ⟨j, hj, (opp_eq_iff P (pr i j)).2 hP, ?_⟩
    rcases h with h | h
    · left
      rw [h, neg_neg]
    · right
      rw [h]
      abel

/-- **C4-R3.**  `Δ(C(y, d)) = E(−y, d)`. -/
theorem map_dual_C (y : Fin 4 → R) (d : Fin 4) :
    (C y d).map (dual (R := R)).toEmbedding = E (-y) d := by
  ext ⟨z, P⟩
  rw [Finset.mem_map_equiv]
  show ((-z, opp P) : Face R) ∈ C y d ↔ _
  rw [mem_C, mem_E]
  constructor
  · rintro ⟨a, ha, hP, h⟩
    refine ⟨a, ha, ?_, ?_⟩
    · have h1 := (opp_eq_iff P (opp (pr d a))).1 hP
      rw [opp_opp] at h1
      exact h1
    · rcases h with h | h
      · left
        rw [← h, neg_neg]
      · right
        rw [← neg_neg z, h]
        abel
  · rintro ⟨a, ha, hP, h⟩
    refine ⟨a, ha, by rw [hP], ?_⟩
    rcases h with h | h
    · left
      rw [h, neg_neg]
    · right
      rw [h]
      abel

theorem range_dual_Crow :
    Set.range (fun p : (Fin 4 → R) × Fin 4 => (Crow p).map (dual (R := R)).toEmbedding)
      = Set.range (Erow (R := R)) := by
  ext s
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(-p.1, p.2), (map_dual_C p.1 p.2).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(-p.1, p.2), ?_⟩
    show (C (-p.1) p.2).map (dual (R := R)).toEmbedding = E p.1 p.2
    rw [map_dual_C, neg_neg]

theorem range_dual_Erow :
    Set.range (fun p : (Fin 4 → R) × Fin 4 => (Erow p).map (dual (R := R)).toEmbedding)
      = Set.range (Crow (R := R)) := by
  ext s
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(-p.1, p.2), (map_dual_E p.1 p.2).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(-p.1, p.2), ?_⟩
    show (E (-p.1) p.2).map (dual (R := R)).toEmbedding = C p.1 p.2
    rw [map_dual_E, neg_neg]

/-- **Lower bound, sector X of the model (C4-R3).**  For the X sector the checks are the
cube rows and the stabilizers the edge rows; the duality carries it onto sector Z. -/
theorem toric_lower_bound_X [Nontrivial R] (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6)
    {v : Face R → ZMod 2} (hv : v ∈ kerOf (Crow (R := R)))
    (hns : v ∉ rowSpace (Erow (R := R))) : Fintype.card R ^ 2 ≤ wt v := by
  have h1 : relabel (dual (R := R)) v ∈ kerOf (Erow (R := R)) := by
    rw [← kerOf_eq_of_range_eq range_dual_Crow, relabel_mem_kerOf]
    exact hv
  have h2 : relabel (dual (R := R)) v ∉ rowSpace (Crow (R := R)) := by
    rw [← rowSpace_eq_of_range_eq range_dual_Erow, relabel_mem_rowSpace]
    exact hns
  have h3 := toric_lower_bound hgen hdim h1 h2
  rwa [wt_relabel] at h3

/-! ### C4-R13: no nonzero cycle below weight six (control path) -/

theorem e_injective [Nontrivial R] {i j : Fin 4} (h : (e i : Fin 4 → R) = e j) : i = j := by
  by_contra hne
  have h1 := congrFun h i
  rw [e_same, e_ne hne] at h1
  exact one_ne_zero h1

theorem add_e_ne [Nontrivial R] (x : Fin 4 → R) (j : Fin 4) : x + e j ≠ x := by
  intro h
  apply e_ne_zero (R := R) j
  have h2 : x + e j = x + 0 := by rw [add_zero]; exact h
  exact add_left_cancel h2

theorem sub_e_ne [Nontrivial R] (x : Fin 4 → R) (j : Fin 4) : x - e j ≠ x := by
  intro h
  apply e_ne_zero (R := R) j
  have h2 : x - e j = x - 0 := by rw [sub_zero]; exact h
  exact sub_right_injective h2

/-- The edges `(x, i)` and `(x, j)`, `i ≠ j`, lie on one common face. -/
theorem E_inter_1 [Nontrivial R] {x : Fin 4 → R} {i j : Fin 4} (hij : i ≠ j) {q : Face R}
    (h1 : q ∈ E x i) (h2 : q ∈ E x j) : q = (x, pr i j) := by
  obtain ⟨z, P⟩ := q
  obtain ⟨j1, hj1, hP1, hz1⟩ := mem_E.1 h1
  obtain ⟨j2, hj2, hP2, hz2⟩ := mem_E.1 h2
  obtain ⟨e1, e2⟩ := pr_two i j j1 j2 hij hj1 hj2 (hP1.symm.trans hP2)
  rw [e1] at hz1 hP1
  rw [e2] at hz2
  rcases hz1 with hz1 | hz1
  · rw [hz1, hP1]
  · exfalso
    rcases hz2 with hz2 | hz2
    · rw [hz1] at hz2
      exact sub_e_ne x j hz2
    · rw [hz1] at hz2
      exact hij (e_injective (sub_right_injective hz2)).symm

/-- The parallel edges `(x, i)` and `(x + e_j, i)` lie on one common face.  This is where
the period must be at least 3 (`1 + 1 ≠ 0`). -/
theorem E_inter_2 [Nontrivial R] (h2 : (1 : R) + 1 ≠ 0) {x : Fin 4 → R} {i j : Fin 4}
    {q : Face R} (h1 : q ∈ E x i) (h1' : q ∈ E (x + e j) i) :
    q = (x, pr i j) := by
  obtain ⟨z, P⟩ := q
  obtain ⟨j1, hj1, hP1, hz1⟩ := mem_E.1 h1
  obtain ⟨j2, hj2, hP2, hz2⟩ := mem_E.1 h1'
  have e12 : j1 = j2 := pr_inj_right i j1 j2 hj1 hj2 (hP1.symm.trans hP2)
  rw [← e12] at hz2
  rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
  · exfalso
    rw [hz1] at hz2
    exact add_e_ne x j hz2.symm
  · have h3 : (e j : Fin 4 → R) = e j1 := by
      rw [hz1] at hz2
      exact (add_left_cancel (eq_sub_iff_add_eq.1 hz2)).symm
    have hj : j = j1 := e_injective h3
    rw [hz1, hP1, ← hj]
  · exfalso
    rw [hz1] at hz2
    have h3 := congrFun hz2 j
    rw [Pi.sub_apply, Pi.add_apply, e_same] at h3
    by_cases hjj : j = j1
    · rw [← hjj, e_same] at h3
      apply h2
      linear_combination -h3
    · rw [e_ne hjj, sub_zero] at h3
      exact one_ne_zero (α := R) (by linear_combination -h3)
  · exfalso
    rw [hz1] at hz2
    exact add_e_ne x j (sub_left_injective hz2).symm

/-- The edges `(x, i)` and `(x + e_i, j)` lie on one common face. -/
theorem E_inter_3 [Nontrivial R] {x : Fin 4 → R} {i j : Fin 4} (hij : i ≠ j) {q : Face R}
    (h1 : q ∈ E x i) (h1' : q ∈ E (x + e i) j) : q = (x, pr i j) := by
  obtain ⟨z, P⟩ := q
  obtain ⟨j1, hj1, hP1, hz1⟩ := mem_E.1 h1
  obtain ⟨j2, hj2, hP2, hz2⟩ := mem_E.1 h1'
  obtain ⟨e1, e2⟩ := pr_two i j j1 j2 hij hj1 hj2 (hP1.symm.trans hP2)
  rw [e1] at hz1 hP1
  rw [e2, add_sub_cancel_right] at hz2
  rcases hz1 with hz1 | hz1
  · rw [hz1, hP1]
  · exfalso
    rcases hz2 with hz2 | hz2
    · rw [hz1] at hz2
      have h3 := congrFun hz2 i
      rw [Pi.sub_apply, Pi.add_apply, e_same, e_ne hij, sub_zero] at h3
      exact one_ne_zero (α := R) (by linear_combination -h3)
    · rw [hz1] at hz2
      exact sub_e_ne x j hz2

/-- The edges `(x + e_j, i)` and `(x + e_i, j)` lie on one common face. -/
theorem E_inter_4 [Nontrivial R] {x : Fin 4 → R} {i j : Fin 4} (hij : i ≠ j) {q : Face R}
    (h1 : q ∈ E (x + e j) i) (h1' : q ∈ E (x + e i) j) : q = (x, pr i j) := by
  obtain ⟨z, P⟩ := q
  obtain ⟨j1, hj1, hP1, hz1⟩ := mem_E.1 h1
  obtain ⟨j2, hj2, hP2, hz2⟩ := mem_E.1 h1'
  obtain ⟨e1, e2⟩ := pr_two i j j1 j2 hij hj1 hj2 (hP1.symm.trans hP2)
  rw [e1, add_sub_cancel_right] at hz1
  rw [e1] at hP1
  rw [e2, add_sub_cancel_right] at hz2
  rcases hz1 with hz1 | hz1
  · exfalso
    rcases hz2 with hz2 | hz2
    · rw [hz1] at hz2
      exact hij (e_injective (add_left_cancel hz2)).symm
    · rw [hz1] at hz2
      exact add_e_ne x j hz2
  · rw [hz1, hP1]

/-- **C4-R13, the local argument.**  If `1 + 1 ≠ 0` in `R` (period ≥ 3), a nonzero cycle has
at least five faces: a face and, on each of its four edges, a further face, all distinct
because two distinct faces share at most one edge. -/
theorem five_le_wt_of_cycle [Nontrivial R] (h2 : (1 : R) + 1 ≠ 0) {c : Face R → ZMod 2}
    (hc : c ∈ kerOf (Erow (R := R))) (hc0 : c ≠ 0) : 5 ≤ wt c := by
  obtain ⟨⟨x, P⟩, hσ⟩ : ∃ σ, c σ ≠ 0 := by
    by_contra hcon
    apply hc0
    funext q
    by_contra hq
    exact hcon ⟨q, hq⟩
  obtain ⟨i, j, hij, rfl⟩ : ∃ i j, i ≠ j ∧ P = pr i j :=
    ⟨lo P, hi P, lo_ne_hi P, (pr_lo_hi P).symm⟩
  have m1 : ((x, pr i j) : Face R) ∈ E x i := mem_E.2 ⟨j, Ne.symm hij, rfl, Or.inl rfl⟩
  have m2 : ((x, pr i j) : Face R) ∈ E x j := mem_E.2 ⟨i, hij, pr_comm i j, Or.inl rfl⟩
  have m3 : ((x, pr i j) : Face R) ∈ E (x + e j) i :=
    mem_E.2 ⟨j, Ne.symm hij, rfl, Or.inr (by rw [add_sub_cancel_right])⟩
  have m4 : ((x, pr i j) : Face R) ∈ E (x + e i) j :=
    mem_E.2 ⟨i, hij, pr_comm i j, Or.inr (by rw [add_sub_cancel_right])⟩
  obtain ⟨t1, ht1, n1, c1⟩ := exists_other_of_parity_zero (hc (x, i)) m1 hσ
  obtain ⟨t2, ht2, n2, c2⟩ := exists_other_of_parity_zero (hc (x, j)) m2 hσ
  obtain ⟨t3, ht3, n3, c3⟩ := exists_other_of_parity_zero (hc (x + e j, i)) m3 hσ
  obtain ⟨t4, ht4, n4, c4⟩ := exists_other_of_parity_zero (hc (x + e i, j)) m4 hσ
  have d12 : t1 ≠ t2 := by
    intro h
    rw [← h] at ht2
    exact n1 (E_inter_1 hij ht1 ht2)
  have d13 : t1 ≠ t3 := by
    intro h
    rw [← h] at ht3
    exact n1 (E_inter_2 h2 ht1 ht3)
  have d14 : t1 ≠ t4 := by
    intro h
    rw [← h] at ht4
    exact n1 (E_inter_3 hij ht1 ht4)
  have d23 : t2 ≠ t3 := by
    intro h
    rw [← h] at ht3
    have h3 := E_inter_3 (Ne.symm hij) ht2 ht3
    rw [pr_comm j i] at h3
    exact n2 h3
  have d24 : t2 ≠ t4 := by
    intro h
    rw [← h] at ht4
    have h3 := E_inter_2 h2 ht2 ht4
    rw [pr_comm j i] at h3
    exact n2 h3
  have d34 : t3 ≠ t4 := by
    intro h
    rw [← h] at ht4
    exact n3 (E_inter_4 hij ht3 ht4)
  have hsub : ({(x, pr i j), t1, t2, t3, t4} : Finset (Face R)) ⊆ supp c := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [mem_supp]
    rcases hq with h | h | h | h | h <;> rw [h] <;> assumption
  have hcard : ({(x, pr i j), t1, t2, t3, t4} : Finset (Face R)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact d34
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d23, d24⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d12, d13, d14⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4⟩
  have h5 := Finset.card_le_card hsub
  rw [hcard] at h5
  exact h5

/-- **C4-R13.**  Period ≥ 3 (`1 + 1 ≠ 0`, `|R|² ≥ 6`): every nonzero cycle has at least six
faces.  As in the rule file, the step "a cycle with fewer than `|R|²` faces is a boundary,
hence even" uses C4-R9/R10 and therefore the rank hypothesis `hdim`. -/
theorem six_le_wt_of_cycle [Nontrivial R] (h2 : (1 : R) + 1 ≠ 0)
    (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6)
    (hcard : 6 ≤ Fintype.card R ^ 2) {c : Face R → ZMod 2}
    (hc : c ∈ kerOf (Erow (R := R))) (hc0 : c ≠ 0) : 6 ≤ wt c := by
  by_cases hb : c ∈ rowSpace (Crow (R := R))
  · have h5 := five_le_wt_of_cycle h2 hc hc0
    have hev : ∀ p : (Fin 4 → R) × Fin 4, Even (Crow p).card := by
      intro p
      have h6 : (Crow p).card = 6 := card_C p.1 p.2
      rw [h6]
      decide
    obtain ⟨k, hk⟩ := even_wt_of_mem_rowSpace Crow hev hb
    omega
  · exact le_trans hcard (toric_lower_bound hgen hdim hc hb)

end Model

/-! ## 3. Input ↔ model: what `torus.py` verifies -/

section Input

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **What `torus.py` verifies about its input in one sector** (lines 72–79 and 118–125),
for a numbering `enc` of the faces:

* `checks_eq` — the set of syndrome rows equals the set of edge rows (line 78);
* `stabs_sub` — every stabilizer row is a cube row (line 78);
* `stabs_span` — every cube row lies in the span of the supplied stabilizer rows
  (`missing_rows_tested=0`, i.e. the sets are equal, or the loop 120–125 finds no cube row
  outside the span).

In sector Z, `checks = hx`, `stabs = hz`; in sector X the same test is run on the rows of
`hz`, `hx` mapped through the list `dual`.  These are runtime-checked facts about the
input; they are hypotheses here. -/
structure IsToricModel {ι κ : Type*} (enc : Face R ≃ N) (checks : ι → Finset N)
    (stabs : κ → Finset N) : Prop where
  checks_eq : Set.range checks
    = Set.range fun p : (Fin 4 → R) × Fin 4 => (Erow p).map enc.toEmbedding
  stabs_sub : Set.range stabs
    ⊆ Set.range fun p : (Fin 4 → R) × Fin 4 => (Crow p).map enc.toEmbedding
  stabs_span : ∀ p : (Fin 4 → R) × Fin 4,
    indicator ((Crow p).map enc.toEmbedding) ∈ rowSpace stabs

namespace IsToricModel

variable {ι κ : Type*} {enc : Face R ≃ N} {checks : ι → Finset N} {stabs : κ → Finset N}

/-- **C4-R2.**  The zero-syndrome supports of the input are the 2-cycles `Z`. -/
theorem mem_kerOf (h : IsToricModel enc checks stabs) (v : N → ZMod 2) :
    v ∈ kerOf checks ↔ relabel enc.symm v ∈ kerOf (Erow (R := R)) := by
  rw [kerOf_eq_of_range_eq h.checks_eq, ← relabel_mem_kerOf enc (Erow (R := R)),
    relabel_relabel_symm]

/-- **C4-R2.**  The stabilizer space of the input is the boundary space `B`. -/
theorem mem_rowSpace (h : IsToricModel enc checks stabs) (v : N → ZMod 2) :
    v ∈ rowSpace stabs ↔ relabel enc.symm v ∈ rowSpace (Crow (R := R)) := by
  rw [rowSpace_eq_of_subset_of_mem h.stabs_sub h.stabs_span,
    ← relabel_mem_rowSpace enc (Crow (R := R)), relabel_relabel_symm]

/-- `hx · hzᵀ = 0` follows from the two set tests and C4-R4. -/
theorem comm [Nontrivial R] (h : IsToricModel enc checks stabs) (i : ι) (k : κ) :
    parityOn (checks i) (indicator (stabs k)) = 0 := by
  have h1 : indicator (stabs k) ∈ rowSpace stabs := Submodule.subset_span ⟨k, rfl⟩
  have h2 := rowSpace_Crow_le_kerOf_Erow ((h.mem_rowSpace _).1 h1)
  exact (h.mem_kerOf _).2 h2 i

/-- **The lower bound of one sector (C4-R2, R4 … R10).**  `hdim` is the computed fact
`n − rank E − rank C = 6` (see `finrank_kerOf_eq_of_ranks`). -/
theorem le_wt [Nontrivial R] (h : IsToricModel enc checks stabs)
    (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6)
    (v : N → ZMod 2) (hv : v ∈ kerOf checks) (hns : v ∉ rowSpace stabs) :
    Fintype.card R ^ 2 ≤ wt v := by
  have h3 := toric_lower_bound hgen hdim ((h.mem_kerOf v).1 hv)
    (fun hc => hns ((h.mem_rowSpace v).2 hc))
  rwa [wt_relabel] at h3

/-- **Attainment (C4-R11): the plane `Π₀₁` returned by the program is a logical of weight
`|R|²`.** -/
theorem exists_logical [Nontrivial R] (h : IsToricModel enc checks stabs) :
    ∃ v, v ∈ kerOf checks ∧ v ∉ rowSpace stabs ∧ wt v = Fintype.card R ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := plane_isLogical (R := R) (a := 0) (b := 1) (by decide)
  refine ⟨relabel enc (indicator (plane 0 1)), ?_, ?_, ?_⟩
  · rw [h.mem_kerOf, relabel_symm_relabel]
    exact h1
  · rw [h.mem_rowSpace, relabel_symm_relabel]
    exact h2
  · rw [wt_relabel]
    exact h3

end IsToricModel

/-- **C4-R12.**  If the supplied stabilizer rows are cube rows but span less than all of
them, some cube row that was not supplied is a cycle (C4-R4) outside the supplied span: a
logical of weight 6 of the reduced code. -/
theorem exists_missing_cube [Nontrivial R] {ι κ : Type*} {enc : Face R ≃ N}
    {checks : ι → Finset N} {stabs : κ → Finset N}
    (hchk : Set.range checks
      = Set.range fun p : (Fin 4 → R) × Fin 4 => (Erow p).map enc.toEmbedding)
    (hsub : Set.range stabs
      ⊆ Set.range fun p : (Fin 4 → R) × Fin 4 => (Crow p).map enc.toEmbedding)
    (hne : rowSpace stabs
      ≠ rowSpace (fun p : (Fin 4 → R) × Fin 4 => (Crow p).map enc.toEmbedding)) :
    ∃ p : (Fin 4 → R) × Fin 4, (Crow p).map enc.toEmbedding ∉ Set.range stabs ∧
      indicator ((Crow p).map enc.toEmbedding) ∈ kerOf checks ∧
      indicator ((Crow p).map enc.toEmbedding) ∉ rowSpace stabs ∧
      wt (indicator ((Crow p).map enc.toEmbedding)) = 6 := by
  obtain ⟨p, hp1, hp2⟩ := exists_generator_not_mem hsub hne
  refine ⟨p, hp1, ?_, hp2, ?_⟩
  · rw [kerOf_eq_of_range_eq hchk, ← relabel_indicator, relabel_mem_kerOf]
    exact rowSpace_Crow_le_kerOf_Erow (Submodule.subset_span ⟨p, rfl⟩)
  · rw [wt_indicator, Finset.card_map]
    exact card_C p.1 p.2

/-- **C4-R13 for the input**: using only the syndrome-side test, every nonzero
zero-syndrome support has weight ≥ 6, whatever subset of the cube rows is supplied. -/
theorem six_le_wt_of_ne_zero [Nontrivial R] (h2 : (1 : R) + 1 ≠ 0)
    (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6)
    (hcard : 6 ≤ Fintype.card R ^ 2) {ι : Type*} {enc : Face R ≃ N} {checks : ι → Finset N}
    (hchk : Set.range checks
      = Set.range fun p : (Fin 4 → R) × Fin 4 => (Erow p).map enc.toEmbedding)
    (v : N → ZMod 2) (hv : v ∈ kerOf checks) (hv0 : v ≠ 0) : 6 ≤ wt v := by
  have h1 : relabel enc.symm v ∈ kerOf (Erow (R := R)) := by
    rw [← relabel_mem_kerOf enc (Erow (R := R)), relabel_relabel_symm,
      ← kerOf_eq_of_range_eq hchk]
    exact hv
  have h3 : relabel enc.symm v ≠ 0 := by
    intro h0
    apply hv0
    rw [← relabel_relabel_symm enc v, h0]
    rfl
  have h4 := six_le_wt_of_cycle h2 hgen hdim hcard h1 h3
  rwa [wt_relabel] at h4

/-- **The model passes the sector-X test with the duality as relabelling (C4-R3).**  The
checks of sector X are the cube rows, its stabilizers the edge rows; mapped through `dual`
they are the edge rows, resp. the cube rows.  (`torus.py` checks this on the input instead
of using it; it is true.) -/
theorem model_X :
    IsToricModel (Equiv.refl (Face R))
      (fun p : (Fin 4 → R) × Fin 4 => (Crow p).map (dual (R := R)).toEmbedding)
      (fun p : (Fin 4 → R) × Fin 4 => (Erow p).map (dual (R := R)).toEmbedding) := by
  have m : ∀ s : Finset (Face R), s.map (Equiv.refl (Face R)).toEmbedding = s := by
    intro s
    ext q
    simp
  have h1 : (fun p : (Fin 4 → R) × Fin 4 => (Erow p).map (Equiv.refl (Face R)).toEmbedding)
      = Erow := funext fun _ => m _
  have h2 : (fun p : (Fin 4 → R) × Fin 4 => (Crow p).map (Equiv.refl (Face R)).toEmbedding)
      = Crow := funext fun _ => m _
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    exact range_dual_Crow
  · rw [h2]
    exact le_of_eq range_dual_Erow
  · intro p
    rw [m]
    have h3 : Crow p ∈ Set.range (Crow (R := R)) := Set.mem_range_self p
    rw [← range_dual_Erow] at h3
    obtain ⟨p', hp'⟩ := h3
    rw [← hp']
    exact Submodule.subset_span ⟨p', rfl⟩

/-- **Both sectors of an input that passes the program's tests** (`σ` is the relabelling
applied in sector X, the list `dual`). -/
theorem lower_bound_both_sectors [Nontrivial R] {ι κ : Type*} (enc : Face R ≃ N)
    (σ : Equiv.Perm N) (hx : ι → Finset N) (hz : κ → Finset N)
    (hZ : IsToricModel enc hx hz)
    (hX : IsToricModel enc (fun k => (hz k).map σ.toEmbedding)
      (fun k => (hx k).map σ.toEmbedding))
    (hgen : ∀ s : R, ∃ n : ℕ, (n : R) = s)
    (hdim : Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6) :
    (∀ v, v ∈ kerOf hx → v ∉ rowSpace hz → Fintype.card R ^ 2 ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz → v ∉ rowSpace hx → Fintype.card R ^ 2 ≤ wt v) :=
  ⟨hZ.le_wt hgen hdim, bound_of_relabelled σ hz hx _ (hX.le_wt hgen hdim)⟩

/-- **Attainment in both sectors.** -/
theorem upper_bound_both_sectors [Nontrivial R] {ι κ : Type*} (enc : Face R ≃ N)
    (σ : Equiv.Perm N) (hx : ι → Finset N) (hz : κ → Finset N)
    (hZ : IsToricModel enc hx hz)
    (hX : IsToricModel enc (fun k => (hz k).map σ.toEmbedding)
      (fun k => (hx k).map σ.toEmbedding)) :
    (∃ v, v ∈ kerOf hx ∧ v ∉ rowSpace hz ∧ wt v = Fintype.card R ^ 2) ∧
      (∃ v, v ∈ kerOf hz ∧ v ∉ rowSpace hx ∧ wt v = Fintype.card R ^ 2) :=
  ⟨hZ.exists_logical, exists_of_relabelled σ hz hx _ hX.exists_logical⟩

end Input

/-! ## 4. The program's numbering `6·v + p`, `v = x₀ + L x₁ + L² x₂ + L³ x₃` -/

section Numbering

variable (L : ℕ) [NeZero L]

/-- The vertex index `v = x₀ + L·x₁ + L²·x₂ + L³·x₃` (torus.py:47–48), in Horner form. -/
def vnum (x : Fin 4 → ZMod L) : ℕ :=
  (x 0).val + L * ((x 1).val + L * ((x 2).val + L * (x 3).val))

theorem vnum_eq (x : Fin 4 → ZMod L) :
    vnum L x = (x 0).val + L * (x 1).val + L ^ 2 * (x 2).val + L ^ 3 * (x 3).val := by
  unfold vnum
  ring

/-- The qubit number `6·v + p` of the face `(x, p)`. -/
def fnum (q : Face (ZMod L)) : ℕ := 6 * vnum L q.1 + q.2.val

theorem horner_lt {a b B : ℕ} (ha : a < L) (hb : b < B) : a + L * b < L * B := by
  calc a + L * b < L + L * b := by omega
    _ = L * (b + 1) := by ring
    _ ≤ L * B := Nat.mul_le_mul_left L hb

theorem horner_inj {a b a' b' : ℕ} (ha : a < L) (ha' : a' < L)
    (h : a + L * b = a' + L * b') : a = a' ∧ b = b' := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : (a + L * b) % L = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a' + L * b') % L = a' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
  have haa : a = a' := by rw [← h1, ← h2, h]
  have h3 : L * b = L * b' := by omega
  exact ⟨haa, Nat.eq_of_mul_eq_mul_left hL h3⟩

theorem vnum_lt (x : Fin 4 → ZMod L) : vnum L x < L * (L * (L * L)) :=
  horner_lt L (ZMod.val_lt _) (horner_lt L (ZMod.val_lt _) (horner_lt L (ZMod.val_lt _)
    (ZMod.val_lt _)))

theorem vnum_injective : Function.Injective (vnum L) := by
  intro x y h
  obtain ⟨h0, h⟩ := horner_inj L (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨h1, h⟩ := horner_inj L (ZMod.val_lt _) (ZMod.val_lt _) h
  obtain ⟨h2, h3⟩ := horner_inj L (ZMod.val_lt _) (ZMod.val_lt _) h
  have e0 := ZMod.val_injective L h0
  have e1 := ZMod.val_injective L h1
  have e2 := ZMod.val_injective L h2
  have e3 := ZMod.val_injective L h3
  funext k
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem fnum_lt (q : Face (ZMod L)) : fnum L q < 6 * (L * (L * (L * L))) := by
  have h1 := vnum_lt L q.1
  have h2 := q.2.isLt
  unfold fnum
  omega

theorem fnum_injective : Function.Injective (fnum L) := by
  rintro ⟨x, p⟩ ⟨y, p'⟩ h
  have h1 := p.isLt
  have h2 := p'.isLt
  have h' : 6 * vnum L x + p.val = 6 * vnum L y + p'.val := h
  have hv : vnum L x = vnum L y := by omega
  have hp : p.val = p'.val := by omega
  rw [vnum_injective L hv, Fin.ext hp]

/-- The numbering is a bijection of the `6L⁴` faces onto `{0, …, 6L⁴ − 1}`. -/
noncomputable def enc : Face (ZMod L) ≃ Fin (6 * (L * (L * (L * L)))) :=
  Equiv.ofBijective (fun q => ⟨fnum L q, fnum_lt L q⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => fnum_injective L (Fin.mk.inj h), by
        rw [card_face, ZMod.card, Fintype.card_fin]
        ring⟩)

theorem enc_val (q : Face (ZMod L)) :
    ((enc L q : Fin (6 * (L * (L * (L * L))))) : ℕ) = fnum L q := rfl

/-- The program's list `dual` as a permutation of the qubit numbers: it is a bijection
because `dual` is an involution of the faces and `enc` a bijection (C4-R3, "Δ injective"). -/
noncomputable def dualN : Equiv.Perm (Fin (6 * (L * (L * (L * L))))) :=
  (enc L).symm.trans ((dual (R := ZMod L)).trans (enc L))

theorem dualN_enc (q : Face (ZMod L)) : dualN L (enc L q) = enc L (dual q) := by
  simp [dualN]

/-- The entry of the list `dual` at position `6·v + p` is `6·neg + opposite[p]` with
`neg = Σ ((−x[a]) mod L)·L^a` (torus.py:55–56). -/
theorem dualN_val (q : Face (ZMod L)) :
    ((dualN L (enc L q) : Fin (6 * (L * (L * (L * L))))) : ℕ)
      = 6 * vnum L (fun a => -(q.1 a)) + (5 - q.2.val) := by
  rw [dualN_enc, enc_val]
  show 6 * vnum L (-q.1) + (opp q.2).val = _
  rw [opp_val]
  rfl

theorem neg_val_eq (a : ZMod L) : (-a).val = (L - a.val) % L := ZMod.neg_val' a

/-! ### C4-R1: the index arithmetic of `plus` and `minus` (torus.py:53–54) -/

theorem val_add_one [Fact (1 < L)] (y : ZMod L) :
    ((y + 1).val : ℤ) = y.val + (if y.val < L - 1 then 1 else 1 - (L : ℤ)) := by
  have hy := ZMod.val_lt y
  have hL : 1 < L := Fact.out
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    ring
  · have h1 : y.val + 1 = L := by omega
    rw [h1, Nat.mod_self]
    omega

theorem val_sub_one [Fact (1 < L)] (y : ZMod L) :
    ((y - 1).val : ℤ) = y.val + (if y.val ≠ 0 then -1 else (L : ℤ) - 1) := by
  have h := val_add_one L (y - 1)
  rw [sub_add_cancel] at h
  have hy := ZMod.val_lt (y - 1)
  have hy' := ZMod.val_lt y
  have hL : 1 < L := Fact.out
  split_ifs at h with h1
  · have h2 : y.val ≠ 0 := by omega
    rw [ite_eq_left h2]
    omega
  · have h2 : ¬ (y.val ≠ 0) := by omega
    rw [ite_eq_right h2]
    omega

/-- **C4-R1.**  The program's `plus[a] = v + L^a · (1 if x[a] < L−1 else 1−L)` is the vertex
index of `x + e_a`. -/
theorem vnum_add_e [Fact (1 < L)] (x : Fin 4 → ZMod L) (a : Fin 4) :
    (vnum L (x + e a) : ℤ)
      = vnum L x + (L : ℤ) ^ (a : ℕ) * (if (x a).val < L - 1 then 1 else 1 - (L : ℤ)) := by
  have key : ∀ k, (x + e a : Fin 4 → ZMod L) k = if k = a then x a + 1 else x k := by
    intro k
    by_cases h : k = a
    · subst h
      simp [e]
    · simp [e, h]
  have h1 := val_add_one L (x a)
  unfold vnum
  rw [key 0, key 1, key 2, key 3]
  fin_cases a <;> simp at h1 ⊢ <;> rw [h1] <;> split_ifs <;> ring

/-- **C4-R1.**  The program's `minus[a] = v + L^a · (−1 if x[a] else L−1)` is the vertex
index of `x − e_a`. -/
theorem vnum_sub_e [Fact (1 < L)] (x : Fin 4 → ZMod L) (a : Fin 4) :
    (vnum L (x - e a) : ℤ)
      = vnum L x + (L : ℤ) ^ (a : ℕ) * (if (x a).val ≠ 0 then -1 else (L : ℤ) - 1) := by
  have key : ∀ k, (x - e a : Fin 4 → ZMod L) k = if k = a then x a - 1 else x k := by
    intro k
    by_cases h : k = a
    · subst h
      simp [e]
    · simp [e, h]
  have h1 := val_sub_one L (x a)
  unfold vnum
  rw [key 0, key 1, key 2, key 3]
  fin_cases a <;> simp at h1 ⊢ <;> rw [h1] <;> split_ifs <;> ring

/-- **The model written in the program's numbers passes the sector-Z test.** -/
theorem numbered_model_Z :
    IsToricModel (enc L)
      (fun p : (Fin 4 → ZMod L) × Fin 4 => (Erow p).map (enc L).toEmbedding)
      (fun p : (Fin 4 → ZMod L) × Fin 4 => (Crow p).map (enc L).toEmbedding) :=
  ⟨rfl, le_refl _, fun p => Submodule.subset_span ⟨p, rfl⟩⟩

theorem enc_trans_dualN :
    (enc L).trans (dualN L) = (dual (R := ZMod L)).trans (enc L) := by
  ext q
  simp [dualN]

/-- **… and the sector-X test**: the rows of `hz` (cube rows) and `hx` (edge rows), sent
through the list `dual`, are the edge rows and the cube rows. -/
theorem numbered_model_X :
    IsToricModel (enc L)
      (fun p : (Fin 4 → ZMod L) × Fin 4 =>
        ((Crow p).map (enc L).toEmbedding).map (dualN L).toEmbedding)
      (fun p : (Fin 4 → ZMod L) × Fin 4 =>
        ((Erow p).map (enc L).toEmbedding).map (dualN L).toEmbedding) := by
  have e1 : ∀ s : Finset (Face (ZMod L)),
      (s.map (enc L).toEmbedding).map (dualN L).toEmbedding
        = (s.map (dual (R := ZMod L)).toEmbedding).map (enc L).toEmbedding := by
    intro s
    rw [Finset.map_map, Finset.map_map]
    have h : (enc L).toEmbedding.trans (dualN L).toEmbedding
        = (dual (R := ZMod L)).toEmbedding.trans (enc L).toEmbedding := by
      ext q
      simp [dualN]
    rw [h]
  have hC : (fun p : (Fin 4 → ZMod L) × Fin 4 =>
        ((Crow p).map (enc L).toEmbedding).map (dualN L).toEmbedding)
      = fun p => (Erow (-p.1, p.2)).map (enc L).toEmbedding := by
    funext p
    rw [e1]
    exact congrArg (fun t => t.map (enc L).toEmbedding) (map_dual_C p.1 p.2)
  have hE : (fun p : (Fin 4 → ZMod L) × Fin 4 =>
        ((Erow p).map (enc L).toEmbedding).map (dualN L).toEmbedding)
      = fun p => (Crow (-p.1, p.2)).map (enc L).toEmbedding := by
    funext p
    rw [e1]
    exact congrArg (fun t => t.map (enc L).toEmbedding) (map_dual_E p.1 p.2)
  rw [hC, hE]
  refine ⟨?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(-p.1, p.2), rfl⟩
    · rintro ⟨p, rfl⟩
      refine ⟨(-p.1, p.2), ?_⟩
      show (Erow (- -p.1, p.2)).map (enc L).toEmbedding = _
      rw [neg_neg]
  · rintro _ ⟨p, rfl⟩
    exact ⟨(-p.1, p.2), rfl⟩
  · intro p
    have h : (Crow p).map (enc L).toEmbedding
        = (fun p : (Fin 4 → ZMod L) × Fin 4 => (Crow (-p.1, p.2)).map (enc L).toEmbedding)
          (-p.1, p.2) := by
      show _ = (Crow (- -p.1, p.2)).map (enc L).toEmbedding
      rw [neg_neg]
    rw [h]
    exact Submodule.subset_span ⟨(-p.1, p.2), rfl⟩

end Numbering

/-! ## 5. code4: L = 6 -/

section Instance

/-- **code4, d = 36.**  Hypotheses, none of them re-proved here:

* `hZ`, `hX` — runtime-checked facts about the input (torus.py:72–79; equality of the
  stabilizer side from `missing_rows_tested=0`): the rows of `hx` are the edge rows and
  those of `hz` the cube rows in the numbering `6·v + p`, and the same for the rows of
  `hz`, `hx` mapped through the list `dual`;
* `hrE`, `hrC` — computed by the program (torus.py:81–86, stderr `ranks=3885,3885`): the
  ranks of the 5184 edge rows and of the 5184 cube rows.  (By `finrank_rowSpace_map` it
  does not matter in which numbering the ranks are computed.)

Conclusion: every X- and Z-type logical has weight ≥ 36, and both sectors contain a logical
of weight exactly 36. -/
theorem code4_distance {ι κ : Type*}
    (hx : ι → Finset (Fin (6 * (6 * (6 * (6 * 6))))))
    (hz : κ → Finset (Fin (6 * (6 * (6 * (6 * 6))))))
    (hZ : IsToricModel (enc 6) hx hz)
    (hX : IsToricModel (enc 6) (fun k => (hz k).map (dualN 6).toEmbedding)
      (fun k => (hx k).map (dualN 6).toEmbedding))
    (hrE : Module.finrank (ZMod 2) (rowSpace (Erow (R := ZMod 6))) = 3885)
    (hrC : Module.finrank (ZMod 2) (rowSpace (Crow (R := ZMod 6))) = 3885) :
    (∀ v, v ∈ kerOf hx → v ∉ rowSpace hz → 36 ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz → v ∉ rowSpace hx → 36 ≤ wt v) ∧
      (∃ v, v ∈ kerOf hx ∧ v ∉ rowSpace hz ∧ wt v = 36) ∧
      (∃ v, v ∈ kerOf hz ∧ v ∉ rowSpace hx ∧ wt v = 36) := by
  have : Fact (1 < 6) := ⟨by norm_num⟩
  have hgen : ∀ s : ZMod 6, ∃ n : ℕ, (n : ZMod 6) = s := fun s => ⟨s.val, ZMod.natCast_zmod_val s⟩
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  have hdim := finrank_kerOf_eq_of_ranks (R := ZMod 6) 3885 3885 hrE hrC
    (by rw [hcard]; norm_num)
  have hl := lower_bound_both_sectors (enc 6) (dualN 6) hx hz hZ hX hgen hdim
  have hu := upper_bound_both_sectors (enc 6) (dualN 6) hx hz hZ hX
  rw [hcard] at hl hu
  exact ⟨hl.1, hl.2, hu.1, hu.2⟩

/-- code4, control path (C4-R13): with only the syndrome side matching the model, every
nonzero zero-syndrome support has at least six qubits. -/
theorem code4_six_le_wt {ι : Type*} (hx : ι → Finset (Fin (6 * (6 * (6 * (6 * 6))))))
    (hchk : Set.range hx
      = Set.range fun p : (Fin 4 → ZMod 6) × Fin 4 => (Erow p).map (enc 6).toEmbedding)
    (hrE : Module.finrank (ZMod 2) (rowSpace (Erow (R := ZMod 6))) = 3885)
    (hrC : Module.finrank (ZMod 2) (rowSpace (Crow (R := ZMod 6))) = 3885)
    (v : Fin (6 * (6 * (6 * (6 * 6)))) → ZMod 2) (hv : v ∈ kerOf hx) (hv0 : v ≠ 0) :
    6 ≤ wt v := by
  have : Fact (1 < 6) := ⟨by norm_num⟩
  have hgen : ∀ s : ZMod 6, ∃ n : ℕ, (n : ZMod 6) = s := fun s => ⟨s.val, ZMod.natCast_zmod_val s⟩
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  have hdim := finrank_kerOf_eq_of_ranks (R := ZMod 6) 3885 3885 hrE hrC
    (by rw [hcard]; norm_num)
  exact six_le_wt_of_ne_zero (R := ZMod 6) (by decide) hgen hdim (by rw [hcard]; norm_num)
    hchk v hv hv0

end Instance

end QEDVerify.Code04

/-! ## Axiom audit -/

#print axioms QEDVerify.Code04.E_orth_C
#print axioms QEDVerify.Code04.rowSpace_Crow_le_kerOf_Erow
#print axioms QEDVerify.Code04.card_E
#print axioms QEDVerify.Code04.card_C
#print axioms QEDVerify.Code04.finrank_kerOf_add_finrank_rowSpace
#print axioms QEDVerify.Code04.finrank_kerOf_eq_of_ranks
#print axioms QEDVerify.Code04.finrank_rowSpace_map
#print axioms QEDVerify.Code04.parityOn_slice_indicator_C
#print axioms QEDVerify.Code04.parity_slice_shift
#print axioms QEDVerify.Code04.parity_slice_const
#print axioms QEDVerify.Code04.slice_disjoint
#print axioms QEDVerify.Code04.plane_mem_kerOf
#print axioms QEDVerify.Code04.parityOn_slice_plane
#print axioms QEDVerify.Code04.card_plane
#print axioms QEDVerify.Code04.mem_rowSpace_of_parities_vanish
#print axioms QEDVerify.Code04.card_sq_le_wt_of_odd_slice
#print axioms QEDVerify.Code04.toric_lower_bound
#print axioms QEDVerify.Code04.plane_isLogical
#print axioms QEDVerify.Code04.map_dual_E
#print axioms QEDVerify.Code04.map_dual_C
#print axioms QEDVerify.Code04.toric_lower_bound_X
#print axioms QEDVerify.Code04.five_le_wt_of_cycle
#print axioms QEDVerify.Code04.six_le_wt_of_cycle
#print axioms QEDVerify.Code04.IsToricModel.le_wt
#print axioms QEDVerify.Code04.IsToricModel.exists_logical
#print axioms QEDVerify.Code04.IsToricModel.comm
#print axioms QEDVerify.Code04.exists_missing_cube
#print axioms QEDVerify.Code04.six_le_wt_of_ne_zero
#print axioms QEDVerify.Code04.model_X
#print axioms QEDVerify.Code04.lower_bound_both_sectors
#print axioms QEDVerify.Code04.upper_bound_both_sectors
#print axioms QEDVerify.Code04.dualN_val
#print axioms QEDVerify.Code04.vnum_add_e
#print axioms QEDVerify.Code04.vnum_sub_e
#print axioms QEDVerify.Code04.numbered_model_Z
#print axioms QEDVerify.Code04.numbered_model_X
#print axioms QEDVerify.Code04.code4_distance
#print axioms QEDVerify.Code04.code4_six_le_wt
