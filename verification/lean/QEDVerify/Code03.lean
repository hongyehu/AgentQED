/-
code3 and code5: square hypergraph products of one circulant (`product.py`), and the
fallback search `generic.py`.

Rule numbers (C3-R1 … C3-R13, C5-R7, C5-R14, G-R1 … G-R5) refer to
`verification/rules/BY_CODE.md`.

What is proved here, for an arbitrary finite abelian group `G` (the programs use
`G = ZMod m`, m = 63 or 85) and arbitrary shift sets `f g : Finset G`:

* the check lists of the reviewer's model, `chk f g i j = {(0,i+a,j)} ∪ {(1,i,j-a)}` and
  `bnd f g i j = {(0,i,j+a)} ∪ {(1,i-a,j)}`, are an instance of the shared product theorem
  with `A = circ f`, `B = circ g`:  zero syndrome ⇔ `A U + V B = 0`  (`kerOf_chkRow`) and
  row space of the `bnd` rows = `{(S B, A S)}`  (`rowSpace_bndRow`);
* hence the Z-sector bound `min (d (ker circ f)) (d (left kernel of circ g))`
  (`IsProductModel.min_le_wt`), for any relabelling of the qubits, in particular for the
  program's numbering `q = b·m² + m·i + j` (`enc`) and for that numbering composed with the
  coordinate transposition used in sector X (`tauN`, `tauN_val`);
* the transposition carries the X sector of the model `M(f,g)` onto the Z sector of
  `M(g,f)` (`map_tau_bnd`, `map_tau_chk`, `model_X`), so sector X is bounded by
  `min (d (ker circ g)) (d (left kernel of circ f))`: the four classical distances are used
  two per sector and in the right sector, by proof;
* `(circ F)ᵀ = circ (-F)` and coordinate reversal maps `ker (circ F)` onto the left kernel
  of `circ F` preserving weight (C3-R7(a), C5-R7(c));
* attainment: a kernel word placed in one column / one row is a logical of that weight
  (C3-R10); the control-path rules C3-R11, C3-R12; the parity rule C5-R14;
* the search rules G-R1, G-R4, and G-R5 for a Lean model of the recursion of `generic.py`
  (`search_sound`, `search_complete`).

Computed by the programs, NOT re-proved here (they enter as explicit hypotheses):
the minimum weights of the factor codes (`∀ x ≠ 0, circ f *ᵥ x = 0 → d ≤ wt x`, with
d = 32 for m = 63, f = {0,1,6} and d = 40 for m = 85, f = {0,1,16}), the existence of a
word of that weight, and the row-set identities between the input file and the model.
-/
import QEDVerify

set_option linter.unusedSectionVars false

namespace QEDVerify.Code03

open Finset Matrix

/-! ## 0. Check lists: sets of rows, relabelling, missing generators -/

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

/-- Over `ZMod 2`, `dot y k` is the parity of `k` on the support of `y`. -/
theorem dot_eq_parityOn_supp (y k : Q → ZMod 2) : dot y k = parityOn (supp y) k := by
  have h : y = indicator (supp y) := eq_of_supp_eq (by rw [supp_indicator])
  conv_lhs => rw [h]
  exact dot_indicator _ _

/-- The kernel depends only on the SET of rows (C3-R1, C4-R2: "sets, not multisets"). -/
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

/-- The row space depends only on the set of rows. -/
theorem rowSpace_eq_of_range_eq {ι κ : Type*} {H : ι → Finset Q} {H' : κ → Finset Q}
    (h : Set.range H = Set.range H') : rowSpace H = rowSpace H' :=
  le_antisymm (rowSpace_le_of_range_subset (le_of_eq h))
    (rowSpace_le_of_range_subset (le_of_eq h.symm))

/-- C3-R2, first half: a subset `P` of the generators `G` that spans every generator has
the same row space as `G`. -/
theorem rowSpace_eq_of_subset_of_mem {ι κ : Type*} {P : ι → Finset Q} {G : κ → Finset Q}
    (hsub : Set.range P ⊆ Set.range G) (hspan : ∀ k, indicator (G k) ∈ rowSpace P) :
    rowSpace P = rowSpace G :=
  le_antisymm (rowSpace_le_of_range_subset hsub) (rowSpace_le_of_mem hspan)

/-- **Missing generator (C3-R11, C4-R12, LT-2).**  If the supplied rows `P` are among the
generators `G` and span a different space, some generator that is not supplied lies
outside the supplied span. -/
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

/-! ### Relabelling the qubits (C3-R3, LT-1) -/

variable {Q' : Type*} [Fintype Q'] [DecidableEq Q']

/-- Move a vector along a bijection of the qubits.  For a permutation this is the shared
`permute`. -/
def relabel (e : Q ≃ Q') (v : Q → ZMod 2) : Q' → ZMod 2 := fun q => v (e.symm q)

theorem relabel_eq_permute (σ : Equiv.Perm Q) (v : Q → ZMod 2) : relabel σ v = permute σ v :=
  rfl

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

/-- Relabelling preserves the weight. -/
theorem wt_relabel (e : Q ≃ Q') (v : Q → ZMod 2) : wt (relabel e v) = wt v := by
  unfold wt
  rw [supp_relabel, Finset.card_map]

theorem relabel_indicator (e : Q ≃ Q') (s : Finset Q) :
    relabel e (indicator s) = indicator (s.map e.toEmbedding) := by
  funext q
  simp only [relabel, indicator, Finset.mem_map_equiv]

/-- Relabelling rows and vector together preserves zero syndrome. -/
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

/-- Relabelling rows and vector together preserves membership in the row space. -/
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

/-- **C3-R3 in the program's form.**  If a bound holds for the rows relabelled by a qubit
permutation `σ` (the program's `orient`), it holds for the original rows. -/
theorem bound_of_relabelled {ι κ : Type*} (σ : Equiv.Perm Q) (checks : ι → Finset Q)
    (stabs : κ → Finset Q) (d : ℕ)
    (h : ∀ v, v ∈ kerOf (fun k => (checks k).map σ.toEmbedding) →
      v ∉ rowSpace (fun k => (stabs k).map σ.toEmbedding) → d ≤ wt v) :
    ∀ v, v ∈ kerOf checks → v ∉ rowSpace stabs → d ≤ wt v := by
  intro v hv hns
  have h1 := h (relabel σ v) ((relabel_mem_kerOf σ checks v).2 hv)
    (fun hc => hns ((relabel_mem_rowSpace σ stabs v).1 hc))
  rwa [wt_relabel] at h1

/-- The converse direction, for witnesses: a logical of the relabelled rows gives a logical
of the same weight of the original rows. -/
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

/-! ### The program's `orthogonal_lower` (C3-R12, LT-13) -/

open Classical in
/-- `δ(K)` of C3-R12 (`orthogonal_lower`, product.py:62–68): 1 if some coordinate vanishes
on `K`, 2 if two coordinates agree on `K`, 3 otherwise.  `K` may be any set of vectors, for
instance a basis: a coordinate vanishes (two coordinates agree) on a basis iff it does on the
span, and the bound below only uses the vectors of `K` themselves. -/
noncomputable def delta (K : Set (Q → ZMod 2)) : ℕ :=
  if ∃ j, ∀ k ∈ K, k j = 0 then 1
  else if ∃ j j', j ≠ j' ∧ ∀ k ∈ K, k j = k j' then 2 else 3

/-- `δ(K) ≤ d(K^⊥)`: a nonzero vector orthogonal to `K` has weight at least `δ(K)`. -/
theorem delta_le_wt {K : Set (Q → ZMod 2)} {y : Q → ZMod 2} (hy : ∀ k ∈ K, dot y k = 0)
    (hy0 : y ≠ 0) : delta K ≤ wt y := by
  have h0 : wt y ≠ 0 := fun h => hy0 (eq_zero_of_wt_eq_zero h)
  have key1 : (¬ ∃ j, ∀ k ∈ K, k j = 0) → wt y ≠ 1 := by
    intro h1 hw
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hw
    apply h1
    refine ⟨j, fun k hk => ?_⟩
    have h2 := hy k hk
    rw [dot_eq_parityOn_supp, hj] at h2
    unfold parityOn at h2
    rwa [Finset.sum_singleton] at h2
  have key2 : (¬ ∃ j j', j ≠ j' ∧ ∀ k ∈ K, k j = k j') → wt y ≠ 2 := by
    intro h1 hw
    obtain ⟨j, j', hne, hjj⟩ := Finset.card_eq_two.1 hw
    apply h1
    refine ⟨j, j', hne, fun k hk => ?_⟩
    have h2 := hy k hk
    rw [dot_eq_parityOn_supp, hjj] at h2
    unfold parityOn at h2
    rw [Finset.sum_pair hne] at h2
    exact zmod2_eq_of_add_eq_zero h2
  unfold delta
  split_ifs with h1 h2
  · omega
  · have := key1 h1
    omega
  · have := key1 h1
    have := key2 h2
    omega

end General

/-! ## 1. The product code in matrix form (general `A`, `B`) -/

section HGP

variable {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
  [DecidableEq I] [DecidableEq I'] [DecidableEq J] [DecidableEq J']

/-- Block 0 of a support, as a matrix `U`. -/
def blkU (x : (I × J') ⊕ (I' × J) → ZMod 2) : Matrix I J' (ZMod 2) :=
  Matrix.of fun i j => x (Sum.inl (i, j))

/-- Block 1 of a support, as a matrix `V`. -/
def blkV (x : (I × J') ⊕ (I' × J) → ZMod 2) : Matrix I' J (ZMod 2) :=
  Matrix.of fun i j => x (Sum.inr (i, j))

theorem blkU_add (x y : (I × J') ⊕ (I' × J) → ZMod 2) : blkU (x + y) = blkU x + blkU y := rfl
theorem blkV_add (x y : (I × J') ⊕ (I' × J) → ZMod 2) : blkV (x + y) = blkV x + blkV y := rfl
theorem blkU_smul (c : ZMod 2) (x : (I × J') ⊕ (I' × J) → ZMod 2) :
    blkU (c • x) = c • blkU x := rfl
theorem blkV_smul (c : ZMod 2) (x : (I × J') ⊕ (I' × J) → ZMod 2) :
    blkV (c • x) = c • blkV x := rfl
theorem blkU_zero : blkU (0 : (I × J') ⊕ (I' × J) → ZMod 2) = 0 := rfl
theorem blkV_zero : blkV (0 : (I × J') ⊕ (I' × J) → ZMod 2) = 0 := rfl

theorem eq_zero_of_blk_eq_zero {x : (I × J') ⊕ (I' × J) → ZMod 2} (hU : blkU x = 0)
    (hV : blkV x = 0) : x = 0 := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · exact Matrix.ext_iff.2 hU i j
  · exact Matrix.ext_iff.2 hV i j

/-- The weight of a support is the number of nonzero entries of `U` plus that of `V`. -/
theorem wt_eq_mwt_add_mwt (x : (I × J') ⊕ (I' × J) → ZMod 2) :
    wt x = Product.mwt (blkU x) + Product.mwt (blkV x) := by
  have h : supp x = (univ.filter fun p : I × J' => blkU x p.1 p.2 ≠ 0).disjSum
      (univ.filter fun p : I' × J => blkV x p.1 p.2 ≠ 0) := by
    ext q
    rcases q with p | p
    · rw [Finset.inl_mem_disjSum]; simp [blkU]
    · rw [Finset.inr_mem_disjSum]; simp [blkV]
  unfold wt Product.mwt
  rw [h, Finset.card_disjSum]

theorem mat_eq_of_add_eq_zero {m n : Type*} {M N : Matrix m n (ZMod 2)} (h : M + N = 0) :
    M = N := by
  ext i j
  have h1 := Matrix.ext_iff.2 h i j
  simp only [Matrix.add_apply, Matrix.zero_apply] at h1
  exact zmod2_eq_of_add_eq_zero h1

/-- Zero-syndrome supports of the product code: `A U + V B = 0`. -/
def cycles (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2)) :
    Submodule (ZMod 2) ((I × J') ⊕ (I' × J) → ZMod 2) where
  carrier := {x | A * blkU x + blkV x * B = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : A * blkU a + blkV a * B = 0 := ha
    have hb' : A * blkU b + blkV b * B = 0 := hb
    show A * blkU (a + b) + blkV (a + b) * B = 0
    rw [blkU_add, blkV_add, Matrix.mul_add, Matrix.add_mul, add_add_add_comm, ha', hb', add_zero]
  zero_mem' := by
    show A * blkU 0 + blkV 0 * B = 0
    rw [blkU_zero, blkV_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  smul_mem' := by
    intro c x hx
    have hx' : A * blkU x + blkV x * B = 0 := hx
    show A * blkU (c • x) + blkV (c • x) * B = 0
    rw [blkU_smul, blkV_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hx', smul_zero]

/-- Stabilizers of the product code: `(U, V) = (S B, A S)`. -/
def bdys (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2)) :
    Submodule (ZMod 2) ((I × J') ⊕ (I' × J) → ZMod 2) where
  carrier := {x | ∃ S : Matrix I J (ZMod 2), blkU x = S * B ∧ blkV x = A * S}
  add_mem' := by
    rintro a b ⟨S, hS1, hS2⟩ ⟨T, hT1, hT2⟩
    refine ⟨S + T, ?_, ?_⟩
    · rw [blkU_add, hS1, hT1, Matrix.add_mul]
    · rw [blkV_add, hS2, hT2, Matrix.mul_add]
  zero_mem' := ⟨0, by rw [blkU_zero, Matrix.zero_mul], by rw [blkV_zero, Matrix.mul_zero]⟩
  smul_mem' := by
    rintro c x ⟨S, hS1, hS2⟩
    refine ⟨c • S, ?_, ?_⟩
    · rw [blkU_smul, hS1, Matrix.smul_mul]
    · rw [blkV_smul, hS2, Matrix.mul_smul]

theorem mem_cycles {A : Matrix I' I (ZMod 2)} {B : Matrix J J' (ZMod 2)}
    {x : (I × J') ⊕ (I' × J) → ZMod 2} : x ∈ cycles A B ↔ A * blkU x + blkV x * B = 0 :=
  Iff.rfl

theorem mem_bdys {A : Matrix I' I (ZMod 2)} {B : Matrix J J' (ZMod 2)}
    {x : (I × J') ⊕ (I' × J) → ZMod 2} :
    x ∈ bdys A B ↔ ∃ S : Matrix I J (ZMod 2), blkU x = S * B ∧ blkV x = A * S :=
  Iff.rfl

/-- C3-R2, last sentence: every element of `{(S B, A S)}` has zero syndrome. -/
theorem bdys_le_cycles (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2)) :
    bdys A B ≤ cycles A B := by
  rintro x ⟨S, hS1, hS2⟩
  show A * blkU x + blkV x * B = 0
  rw [hS1, hS2]
  exact Product.stabilizer_is_cycle A B S

/-- The product code as a sector. -/
def hgp (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2)) :
    Sector ((I × J') ⊕ (I' × J)) :=
  ⟨cycles A B, bdys A B, bdys_le_cycles A B⟩

/-! ### C3-R4: factor projections -/

/-- C3-R4 (i): for `c ∈ ker B` the projection `U c` lies in `ker A`. -/
theorem mulVec_proj_mem_ker {A : Matrix I' I (ZMod 2)} {B : Matrix J J' (ZMod 2)}
    {U : Matrix I J' (ZMod 2)} {V : Matrix I' J (ZMod 2)} (hcyc : A * U + V * B = 0)
    {c : J' → ZMod 2} (hc : B *ᵥ c = 0) : A *ᵥ (U *ᵥ c) = 0 := by
  rw [Matrix.mulVec_mulVec, mat_eq_of_add_eq_zero hcyc, ← Matrix.mulVec_mulVec, hc,
    Matrix.mulVec_zero]

/-- C3-R4 (ii): for `h` in the left kernel of `A` the projection `h V` lies in the left
kernel of `B`. -/
theorem vecMul_proj_mem_leftKer {A : Matrix I' I (ZMod 2)} {B : Matrix J J' (ZMod 2)}
    {U : Matrix I J' (ZMod 2)} {V : Matrix I' J (ZMod 2)} (hcyc : A * U + V * B = 0)
    {h : I' → ZMod 2} (hh : h ᵥ* A = 0) : (h ᵥ* V) ᵥ* B = 0 := by
  rw [Matrix.vecMul_vecMul, ← mat_eq_of_add_eq_zero hcyc, ← Matrix.vecMul_vecMul, hh,
    Matrix.zero_vecMul]

/-- C3-R4 (iii), first half: the projections `U c` vanish on stabilizers. -/
theorem mulVec_proj_stab (B : Matrix J J' (ZMod 2)) (S : Matrix I J (ZMod 2))
    {c : J' → ZMod 2} (hc : B *ᵥ c = 0) : (S * B) *ᵥ c = 0 := by
  rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]

/-- C3-R4 (iii), second half: the projections `h V` vanish on stabilizers. -/
theorem vecMul_proj_stab (A : Matrix I' I (ZMod 2)) (S : Matrix I J (ZMod 2))
    {h : I' → ZMod 2} (hh : h ᵥ* A = 0) : h ᵥ* (A * S) = 0 := by
  rw [← Matrix.vecMul_vecMul, hh, Matrix.zero_vecMul]

open Classical in
/-- C3-R4 (iv): `wt (U c) ≤ #{nonzero rows of U} ≤ wt U`. -/
theorem wt_mulVec_le_rows {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (U : Matrix m n (ZMod 2)) (c : n → ZMod 2) :
    wt (U *ᵥ c) ≤ (univ.filter fun i => ∃ j, U i j ≠ 0).card ∧
      (univ.filter fun i => ∃ j, U i j ≠ 0).card ≤ Product.mwt U := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hcon
    apply mem_supp.1 hi
    have h0 : ∀ j, U i j = 0 := fun j => by
      by_contra hj
      exact hcon ⟨j, hj⟩
    simp [Matrix.mulVec, dotProduct, h0]
  · have hsub : (univ.filter fun i => ∃ j, U i j ≠ 0) ⊆
        (univ.filter fun p : m × n => U p.1 p.2 ≠ 0).image Prod.fst := by
      intro i hi
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_image.2 ⟨(i, j), by simp [hj], rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

theorem exists_ne_zero_of_ne_zero {m n : Type*} {M : Matrix m n (ZMod 2)} (h : M ≠ 0) :
    ∃ i j, M i j ≠ 0 := by
  by_contra hcon
  apply h
  ext i j
  by_contra hij
  exact hcon ⟨i, j, hij⟩

theorem wt_row_le_mwt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n (ZMod 2)) (i : m) : wt (fun j => M i j) ≤ Product.mwt M := by
  unfold wt Product.mwt
  apply Finset.card_le_card_of_injOn (fun j => (i, j))
  · intro j hj
    have hj' : M i j ≠ 0 := (mem_supp (v := fun j => M i j) (q := j)).1 (Finset.mem_coe.1 hj)
    simpa using hj'
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).2

theorem wt_col_le_mwt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n (ZMod 2)) (j : n) : wt (fun i => M i j) ≤ Product.mwt M := by
  unfold wt Product.mwt
  apply Finset.card_le_card_of_injOn (fun i => (i, j))
  · intro i hi
    have hi' : M i j ≠ 0 := (mem_supp (v := fun i => M i j) (q := i)).1 (Finset.mem_coe.1 hi)
    simpa using hi'
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).1

/-! ### C3-R6: the distance bound, with the program's guards -/

/-- **C3-R6.**  Every logical of the product code has weight at least `min dA dB`, where
`dA` bounds the nonzero words of `ker A` — needed only if `ker B ≠ 0` — and `dB` bounds the
nonzero words of the left kernel of `B` — needed only if the left kernel of `A` is nonzero.
These are the guards `a and ker_b`, `bt and ker_at` of `product.py:132,136`.  The two
minimum weights are computed by the program and are hypotheses here. -/
theorem min_le_wt_of_logical (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    (dA dB : ℕ)
    (hdA : (∃ c : J' → ZMod 2, c ≠ 0 ∧ B *ᵥ c = 0) →
      ∀ x : I → ZMod 2, x ≠ 0 → A *ᵥ x = 0 → dA ≤ wt x)
    (hdB : (∃ h : I' → ZMod 2, h ≠ 0 ∧ h ᵥ* A = 0) →
      ∀ y : J → ZMod 2, y ≠ 0 → y ᵥ* B = 0 → dB ≤ wt y)
    {x : (I × J') ⊕ (I' × J) → ZMod 2} (hx : (hgp A B).IsLogical x) :
    min dA dB ≤ wt x := by
  obtain ⟨hcyc, hlog⟩ := hx
  have hcyc' : A * blkU x + blkV x * B = 0 := hcyc
  rw [wt_eq_mwt_add_mwt]
  by_contra hlt
  apply hlog
  apply Product.exists_stabilizer_of_projections_vanish A B _ _ hcyc'
  · intro c hc
    by_contra hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hne (Matrix.mulVec_zero _)
    have h1 := hdA ⟨c, hc0, hc⟩ _ hne (mulVec_proj_mem_ker hcyc' hc)
    have h2 := Product.wt_mulVec_le (blkU x) c
    have h3 := min_le_left dA dB
    omega
  · intro h hh
    by_contra hne
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact hne (Matrix.zero_vecMul _)
    have h1 := hdB ⟨h, hh0, hh⟩ _ hne (vecMul_proj_mem_leftKer hcyc' hh)
    have h2 := Product.wt_vecMul_le (blkV x) h
    have h3 := min_le_right dA dB
    omega

/-! ### C3-R10: a factor word in one column / one row is a logical (attainment) -/

/-- The support `(a e_jᵀ, 0)`: the word `a` written in column `j` of block 0. -/
def colVec (a : I → ZMod 2) (j : J') : (I × J') ⊕ (I' × J) → ZMod 2 :=
  Sum.elim (fun p => if p.2 = j then a p.1 else 0) (fun _ => 0)

/-- The support `(0, e_i tᵀ)`: the word `t` written in row `i` of block 1. -/
def rowVec (t : J → ZMod 2) (i : I') : (I × J') ⊕ (I' × J) → ZMod 2 :=
  Sum.elim (fun _ => 0) (fun p => if p.1 = i then t p.2 else 0)

theorem wt_colVec (a : I → ZMod 2) (j : J') :
    wt (colVec (I' := I') (J := J) a j) = wt a := by
  have hinj : Function.Injective (fun i : I => (Sum.inl (i, j) : (I × J') ⊕ (I' × J))) := by
    intro a b hab
    exact (Prod.mk.inj (Sum.inl.inj hab)).1
  have h : supp (colVec (I' := I') (J := J) a j)
      = (supp a).image (fun i => (Sum.inl (i, j) : (I × J') ⊕ (I' × J))) := by
    ext q
    rw [Finset.mem_image, mem_supp]
    rcases q with ⟨i, j'⟩ | ⟨i, j'⟩
    · show (if j' = j then a i else 0) ≠ 0 ↔ _
      constructor
      · intro h
        by_cases hj : j' = j
        · subst hj
          refine ⟨i, mem_supp.2 ?_, rfl⟩
          simpa using h
        · exfalso
          apply h
          simp [hj]
      · rintro ⟨i₀, h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj heq)
        simpa using mem_supp.1 h
    · show (0 : ZMod 2) ≠ 0 ↔ _
      constructor
      · intro h
        exact absurd rfl h
      · rintro ⟨i₀, _, heq⟩
        exact absurd heq Sum.inl_ne_inr
  unfold wt
  rw [h, Finset.card_image_of_injective _ hinj]

theorem wt_rowVec (t : J → ZMod 2) (i : I') :
    wt (rowVec (I := I) (J' := J') t i) = wt t := by
  have hinj : Function.Injective (fun j : J => (Sum.inr (i, j) : (I × J') ⊕ (I' × J))) := by
    intro a b hab
    exact (Prod.mk.inj (Sum.inr.inj hab)).2
  have h : supp (rowVec (I := I) (J' := J') t i)
      = (supp t).image (fun j => (Sum.inr (i, j) : (I × J') ⊕ (I' × J))) := by
    ext q
    rw [Finset.mem_image, mem_supp]
    rcases q with ⟨i', j⟩ | ⟨i', j⟩
    · show (0 : ZMod 2) ≠ 0 ↔ _
      constructor
      · intro h
        exact absurd rfl h
      · rintro ⟨j₀, _, heq⟩
        exact absurd heq Sum.inr_ne_inl
    · show (if i' = i then t j else 0) ≠ 0 ↔ _
      constructor
      · intro h
        by_cases hi : i' = i
        · subst hi
          refine ⟨j, mem_supp.2 ?_, rfl⟩
          simpa using h
        · exfalso
          apply h
          simp [hi]
      · rintro ⟨j₀, h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
        simpa using mem_supp.1 h
  unfold wt
  rw [h, Finset.card_image_of_injective _ hinj]

/-- **C3-R10, column.**  If `a ∈ ker A`, `a ≠ 0`, and some `c ∈ ker B` has `c j ≠ 0`, then
`(a e_jᵀ, 0)` is a logical of weight `wt a`. -/
theorem colVec_isLogical (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    {a : I → ZMod 2} (ha : A *ᵥ a = 0) (ha0 : a ≠ 0) {c : J' → ZMod 2} (hc : B *ᵥ c = 0)
    {j : J'} (hj : c j ≠ 0) : (hgp A B).IsLogical (colVec a j) := by
  have hU : ∀ i j', blkU (colVec (I' := I') (J := J) a j) i j' = if j' = j then a i else 0 :=
    fun _ _ => rfl
  have hV : blkV (colVec (I' := I') (J := J) a j) = 0 := rfl
  have hUc : blkU (colVec (I' := I') (J := J) a j) *ᵥ c = a := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hU]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, zmod2_ne_zero.1 hj, mul_one]
    · intro j' _ hj'
      rw [ite_eq_right hj', zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨?_, ?_⟩
  · show A * blkU (colVec a j) + blkV (colVec a j) * B = 0
    rw [hV, Matrix.zero_mul, add_zero]
    ext i' j'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [hU]
    by_cases hj' : j' = j
    · simp only [ite_eq_left hj']
      exact congrFun ha i'
    · simp [ite_eq_right hj']
  · rintro ⟨S, hS1, _⟩
    apply ha0
    rw [← hUc, hS1]
    exact mulVec_proj_stab B S hc

/-- **C3-R10, row.**  If `t` is a nonzero word of the left kernel of `B` and some `h` in the
left kernel of `A` has `h i ≠ 0`, then `(0, e_i tᵀ)` is a logical of weight `wt t`. -/
theorem rowVec_isLogical (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    {t : J → ZMod 2} (ht : t ᵥ* B = 0) (ht0 : t ≠ 0) {h : I' → ZMod 2} (hh : h ᵥ* A = 0)
    {i : I'} (hi : h i ≠ 0) : (hgp A B).IsLogical (rowVec t i) := by
  have hV : ∀ i' j, blkV (rowVec (I := I) (J' := J') t i) i' j = if i' = i then t j else 0 :=
    fun _ _ => rfl
  have hU : blkU (rowVec (I := I) (J' := J') t i) = 0 := rfl
  have hhV : h ᵥ* blkV (rowVec (I := I) (J' := J') t i) = t := by
    funext j
    simp only [Matrix.vecMul, dotProduct, hV]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, zmod2_ne_zero.1 hi, one_mul]
    · intro i' _ hi'
      rw [ite_eq_right hi', mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ i) h'
  refine ⟨?_, ?_⟩
  · show A * blkU (rowVec t i) + blkV (rowVec t i) * B = 0
    rw [hU, Matrix.mul_zero, zero_add]
    ext i' j'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [hV]
    by_cases hi' : i' = i
    · simp only [ite_eq_left hi']
      exact congrFun ht j'
    · simp [ite_eq_right hi']
  · rintro ⟨S, _, hS2⟩
    apply ht0
    rw [← hhV, hS2]
    exact vecMul_proj_stab A S hh

/-! ### C3-R12: no short zero-syndrome support at all (control path) -/

/-- **C3-R12, matrix form.**  Every nonzero zero-syndrome support of the product code has
weight at least `min (min dA dB) (eB + eA)`, where `dA`, `dB` bound the nonzero words of
`ker A` and of the left kernel of `B`, `eB` bounds the nonzero words of the row space of
`B` and `eA` those of the column space of `A`.  No stabilizers are involved, so this holds
whatever subset of the `bnd` rows is supplied. -/
theorem min_le_wt_of_cycle (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    (dA dB eA eB : ℕ)
    (hdA : ∀ x : I → ZMod 2, x ≠ 0 → A *ᵥ x = 0 → dA ≤ wt x)
    (hdB : ∀ y : J → ZMod 2, y ≠ 0 → y ᵥ* B = 0 → dB ≤ wt y)
    (heB : ∀ s : J → ZMod 2, s ᵥ* B ≠ 0 → eB ≤ wt (s ᵥ* B))
    (heA : ∀ s : I → ZMod 2, A *ᵥ s ≠ 0 → eA ≤ wt (A *ᵥ s))
    {x : (I × J') ⊕ (I' × J) → ZMod 2} (hx : x ∈ cycles A B) (hx0 : x ≠ 0) :
    min (min dA dB) (eB + eA) ≤ wt x := by
  have hcyc : A * blkU x + blkV x * B = 0 := hx
  have hw := wt_eq_mwt_add_mwt x
  by_cases hU : blkU x = 0
  · -- pure block-1 support: a nonzero row of V lies in the left kernel of B
    have hV : blkV x ≠ 0 := fun hV => hx0 (eq_zero_of_blk_eq_zero hU hV)
    have hVB : blkV x * B = 0 := by
      rw [hU, Matrix.mul_zero, zero_add] at hcyc
      exact hcyc
    obtain ⟨i, j, hij⟩ := exists_ne_zero_of_ne_zero hV
    have hy0 : (fun j => blkV x i j) ≠ 0 := fun h => hij (congrFun h j)
    have hyB : (fun j => blkV x i j) ᵥ* B = 0 := by
      funext j'
      exact Matrix.ext_iff.2 hVB i j'
    have h1 := hdB _ hy0 hyB
    have h2 := wt_row_le_mwt (blkV x) i
    have h3 : min (min dA dB) (eB + eA) ≤ dB := le_trans (min_le_left _ _) (min_le_right _ _)
    omega
  · by_cases hV : blkV x = 0
    · -- pure block-0 support: a nonzero column of U lies in ker A
      have hAU : A * blkU x = 0 := by
        rw [hV, Matrix.zero_mul, add_zero] at hcyc
        exact hcyc
      obtain ⟨i, j, hij⟩ := exists_ne_zero_of_ne_zero hU
      have ha0 : (fun i => blkU x i j) ≠ 0 := fun h => hij (congrFun h i)
      have haA : A *ᵥ (fun i => blkU x i j) = 0 := by
        funext i'
        exact Matrix.ext_iff.2 hAU i' j
      have h1 := hdA _ ha0 haA
      have h2 := wt_col_le_mwt (blkU x) j
      have h3 : min (min dA dB) (eB + eA) ≤ dA := le_trans (min_le_left _ _) (min_le_left _ _)
      omega
    · by_cases hb : x ∈ bdys A B
      · -- mixed stabilizer: a nonzero row of U in row(B), a nonzero column of V in col(A)
        obtain ⟨S, hS1, hS2⟩ := hb
        obtain ⟨i, j, hij⟩ := exists_ne_zero_of_ne_zero hU
        obtain ⟨i', j', hij'⟩ := exists_ne_zero_of_ne_zero hV
        have hrow : (fun j => S i j) ᵥ* B = fun j => blkU x i j := by
          funext j''
          rw [hS1]
          rfl
        have hcol : A *ᵥ (fun i => S i j') = fun i => blkV x i j' := by
          funext i''
          rw [hS2]
          rfl
        have h1 := heB (fun j => S i j) (by rw [hrow]; exact fun h => hij (congrFun h j))
        have h2 := heA (fun i => S i j') (by rw [hcol]; exact fun h => hij' (congrFun h i'))
        rw [hrow] at h1
        rw [hcol] at h2
        have h3 := wt_row_le_mwt (blkU x) i
        have h4 := wt_col_le_mwt (blkV x) j'
        have h5 := min_le_right (min dA dB) (eB + eA)
        omega
      · -- a logical: C3-R6
        have h1 := Product.min_le_weight_of_logical A B (blkU x) (blkV x) dA dB hdA hdB hcyc hb
        have h5 := min_le_left (min dA dB) (eB + eA)
        omega

theorem dot_vecMul_eq_zero (B : Matrix J J' (ZMod 2)) (s : J → ZMod 2) {c : J' → ZMod 2}
    (hc : B *ᵥ c = 0) : dot (s ᵥ* B) c = 0 := by
  have h : dot (s ᵥ* B) c = (s ᵥ* B) ⬝ᵥ c := rfl
  rw [h, ← Matrix.dotProduct_mulVec, hc, dotProduct_zero]

theorem dot_mulVec_eq_zero (A : Matrix I' I (ZMod 2)) (s : I → ZMod 2) {h : I' → ZMod 2}
    (hh : h ᵥ* A = 0) : dot (A *ᵥ s) h = 0 := by
  have h1 : dot (A *ᵥ s) h = (A *ᵥ s) ⬝ᵥ h := rfl
  rw [h1, dotProduct_comm, Matrix.dotProduct_mulVec, hh, zero_dotProduct]

/-- **C3-R12, as the program computes it** (product.py:154–160):
`ℓ = min (d (ker A)) (d (left kernel of B)) (δ(ker B) + δ(left kernel of A))`, with `KB`,
`KA` any sets of kernel vectors (the program's bases `ker_b`, `ker_at`). -/
theorem min_le_wt_of_cycle' (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    (dA dB : ℕ) (KB : Set (J' → ZMod 2)) (KA : Set (I' → ZMod 2))
    (hKB : ∀ c ∈ KB, B *ᵥ c = 0) (hKA : ∀ h ∈ KA, h ᵥ* A = 0)
    (hdA : ∀ x : I → ZMod 2, x ≠ 0 → A *ᵥ x = 0 → dA ≤ wt x)
    (hdB : ∀ y : J → ZMod 2, y ≠ 0 → y ᵥ* B = 0 → dB ≤ wt y)
    {x : (I × J') ⊕ (I' × J) → ZMod 2} (hx : x ∈ cycles A B) (hx0 : x ≠ 0) :
    min (min dA dB) (delta KB + delta KA) ≤ wt x :=
  min_le_wt_of_cycle A B dA dB (delta KA) (delta KB) hdA hdB
    (fun s hs => delta_le_wt (fun c hc => dot_vecMul_eq_zero B s (hKB c hc)) hs)
    (fun s hs => delta_le_wt (fun h hh => dot_mulVec_eq_zero A s (hKA h hh)) hs) hx hx0

/-! ### The stabilizer space as the image of `S ↦ (S B, A S)` -/

/-- The map `S ↦ (S B, A S)`. -/
def bdyMap (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2)) :
    Matrix I J (ZMod 2) →+ ((I × J') ⊕ (I' × J) → ZMod 2) where
  toFun S := Sum.elim (fun p => (S * B) p.1 p.2) (fun p => (A * S) p.1 p.2)
  map_zero' := by
    funext q
    rcases q with p | p <;> simp
  map_add' := by
    intro S T
    funext q
    rcases q with p | p <;> simp [Matrix.add_mul, Matrix.mul_add]

theorem mem_bdys_iff_exists_bdyMap {A : Matrix I' I (ZMod 2)} {B : Matrix J J' (ZMod 2)}
    {x : (I × J') ⊕ (I' × J) → ZMod 2} : x ∈ bdys A B ↔ ∃ S, bdyMap A B S = x := by
  constructor
  · rintro ⟨S, h1, h2⟩
    refine ⟨S, ?_⟩
    funext q
    rcases q with ⟨i, j⟩ | ⟨i, j⟩
    · exact (Matrix.ext_iff.2 h1 i j).symm
    · exact (Matrix.ext_iff.2 h2 i j).symm
  · rintro ⟨S, rfl⟩
    exact ⟨S, rfl, rfl⟩

end HGP

/-! ## 2. Circulants and the concrete check lists of `product.py` -/

section Circulant

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `circ F` is the circulant with `circ F r (r + a) = 1` exactly for `a ∈ F`
(the rule file's `circ(f)`; row `i` of the program's `circulant(F)` has bits `(i+a) mod m`,
product.py:121–122). -/
def circ (F : Finset G) : Matrix G G (ZMod 2) := Matrix.of fun r c => if c - r ∈ F then 1 else 0

theorem circ_apply (F : Finset G) (r c : G) : circ F r c = if c - r ∈ F then 1 else 0 := rfl

theorem circ_apply_add (F : Finset G) (r a : G) :
    circ F r (r + a) = if a ∈ F then 1 else 0 := by
  rw [circ_apply, add_sub_cancel_left]

theorem sum_circ_left (F : Finset G) (i : G) (φ : G → ZMod 2) :
    ∑ k, circ F i k * φ k = ∑ a ∈ F, φ (i + a) := by
  have h1 : ∀ k, circ F i k * φ k = if k - i ∈ F then φ k else 0 := by
    intro k
    rw [circ_apply]
    by_cases h : k - i ∈ F <;> simp [h]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => i + a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [add_sub_cancel_left]; exact ha⟩
  · intro a _ b _ h
    exact add_left_cancel h
  · intro k hk
    exact ⟨k - i, (Finset.mem_filter.1 hk).2, add_sub_cancel i k⟩
  · intro a _
    rfl

theorem sum_circ_right (F : Finset G) (j : G) (φ : G → ZMod 2) :
    ∑ k, φ k * circ F k j = ∑ a ∈ F, φ (j - a) := by
  have h1 : ∀ k, φ k * circ F k j = if j - k ∈ F then φ k else 0 := by
    intro k
    rw [circ_apply]
    by_cases h : j - k ∈ F <;> simp [h]
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => j - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [sub_sub_cancel]; exact ha⟩
  · intro a _ b _ h
    exact sub_right_injective h
  · intro k hk
    exact ⟨j - k, (Finset.mem_filter.1 hk).2, sub_sub_cancel j k⟩
  · intro a _
    rfl

theorem circ_mul_apply (F : Finset G) {n : Type*} (M : Matrix G n (ZMod 2)) (i : G) (j : n) :
    (circ F * M) i j = ∑ a ∈ F, M (i + a) j := by
  rw [Matrix.mul_apply]
  exact sum_circ_left F i (fun k => M k j)

theorem mul_circ_apply (F : Finset G) {n : Type*} (M : Matrix n G (ZMod 2)) (i : n) (j : G) :
    (M * circ F) i j = ∑ a ∈ F, M i (j - a) := by
  rw [Matrix.mul_apply]
  exact sum_circ_right F j (fun k => M i k)

theorem circ_mulVec_apply (F : Finset G) (x : G → ZMod 2) (i : G) :
    (circ F *ᵥ x) i = ∑ a ∈ F, x (i + a) :=
  sum_circ_left F i x

theorem vecMul_circ_apply (F : Finset G) (y : G → ZMod 2) (j : G) :
    (y ᵥ* circ F) j = ∑ a ∈ F, y (j - a) :=
  sum_circ_right F j y

/-- **C3-R7 (a).**  `circ(F)ᵀ = circ(−F)`: the program's `circulant([-a for a in g])` is the
transpose of `circulant(g)`. -/
theorem circ_transpose (F : Finset G) : (circ F)ᵀ = circ (F.image Neg.neg) := by
  ext r c
  rw [Matrix.transpose_apply, circ_apply, circ_apply]
  have h : r - c ∈ F ↔ c - r ∈ F.image Neg.neg := by
    rw [Finset.mem_image]
    constructor
    · intro h
      exact ⟨r - c, h, neg_sub r c⟩
    · rintro ⟨a, ha, h⟩
      have h2 : a = r - c := by rw [← neg_sub c r, ← h, neg_neg]
      rw [← h2]
      exact ha
  by_cases h1 : r - c ∈ F
  · rw [ite_eq_left h1, ite_eq_left (h.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (h.2 h2))]

/-- The kernel of `circ(−F)` is the left kernel of `circ F` (what `kernel(circulant(-g))`
computes is the space the shared product theorem asks for). -/
theorem circ_neg_mulVec (F : Finset G) (y : G → ZMod 2) :
    circ (F.image Neg.neg) *ᵥ y = y ᵥ* circ F := by
  rw [← circ_transpose, Matrix.mulVec_transpose]

/-! ### C5-R7 (c): coordinate reversal -/

/-- Coordinate reversal `(ρ x)_j = x_{-j}` (the program's `reverse`, code5 product.py:129–131). -/
def rev (x : G → ZMod 2) : G → ZMod 2 := fun j => x (-j)

theorem rev_rev (x : G → ZMod 2) : rev (rev x) = x := by
  funext j
  simp [rev]

theorem rev_eq_relabel (x : G → ZMod 2) : rev x = relabel (Equiv.neg G) x := rfl

/-- Reversal preserves the weight. -/
theorem wt_rev (x : G → ZMod 2) : wt (rev x) = wt x := by
  rw [rev_eq_relabel, wt_relabel]

theorem rev_zero : rev (0 : G → ZMod 2) = 0 := rfl

theorem rev_eq_zero {x : G → ZMod 2} : rev x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [← rev_rev x, h, rev_zero]
  · intro h
    rw [h, rev_zero]

theorem rev_add (x y : G → ZMod 2) : rev (x + y) = rev x + rev y := rfl

/-- **C5-R7 (c).**  `circ(F)ᵀ ρ = ρ circ(F)`, written with the left action:
`(ρ x) · circ F = ρ (circ F · x)`. -/
theorem rev_vecMul_circ (F : Finset G) (x : G → ZMod 2) :
    rev x ᵥ* circ F = rev (circ F *ᵥ x) := by
  funext j
  rw [vecMul_circ_apply]
  show _ = (circ F *ᵥ x) (-j)
  rw [circ_mulVec_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  show x (-(j - a)) = x (-j + a)
  rw [neg_sub, sub_eq_neg_add]

/-- The same with a transpose: `circ(F)ᵀ (ρ x) = ρ (circ(F) x)`. -/
theorem circ_transpose_mulVec_rev (F : Finset G) (x : G → ZMod 2) :
    (circ F)ᵀ *ᵥ rev x = rev (circ F *ᵥ x) := by
  rw [Matrix.mulVec_transpose, rev_vecMul_circ]

theorem circ_mulVec_rev (F : Finset G) (y : G → ZMod 2) :
    circ F *ᵥ rev y = rev (y ᵥ* circ F) := by
  funext i
  rw [circ_mulVec_apply]
  show _ = (y ᵥ* circ F) (-i)
  rw [vecMul_circ_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  show y (-(i + a)) = y (-i - a)
  rw [neg_add, sub_eq_add_neg]

/-- Reversal maps `ker (circ F)` onto the left kernel of `circ F` (= `ker (circ F)ᵀ`). -/
theorem rev_mem_leftKer_iff (F : Finset G) (x : G → ZMod 2) :
    rev x ᵥ* circ F = 0 ↔ circ F *ᵥ x = 0 := by
  rw [rev_vecMul_circ, rev_eq_zero]

/-- **C5-R7 (c), consequence.**  A lower bound on the nonzero words of `ker (circ F)` is a
lower bound on the nonzero words of the left kernel, i.e. of `ker (circ F)ᵀ`. -/
theorem leftKer_bound_of_ker_bound (F : Finset G) (d : ℕ)
    (h : ∀ x : G → ZMod 2, x ≠ 0 → circ F *ᵥ x = 0 → d ≤ wt x) :
    ∀ y : G → ZMod 2, y ≠ 0 → y ᵥ* circ F = 0 → d ≤ wt y := by
  intro y hy0 hy
  have h1 := h (rev y) (fun h0 => hy0 (rev_eq_zero.1 h0))
    (by rw [circ_mulVec_rev, hy, rev_zero])
  rwa [wt_rev] at h1

/-- The converse of `leftKer_bound_of_ker_bound`. -/
theorem ker_bound_of_leftKer_bound (F : Finset G) (d : ℕ)
    (h : ∀ y : G → ZMod 2, y ≠ 0 → y ᵥ* circ F = 0 → d ≤ wt y) :
    ∀ x : G → ZMod 2, x ≠ 0 → circ F *ᵥ x = 0 → d ≤ wt x := by
  intro x hx0 hx
  have h1 := h (rev x) (fun h0 => hx0 (rev_eq_zero.1 h0))
    (by rw [rev_vecMul_circ, hx, rev_zero])
  rwa [wt_rev] at h1

/-! ### The rows of the model `M(f, g)` -/

/-- Qubits of the square product: `inl (i, j)` is the program's `(0, i, j)`, `inr (i, j)`
its `(1, i, j)`. -/
abbrev Qubit (G : Type*) := (G × G) ⊕ (G × G)

/-- `chk(i,j) = {(0, i+a, j) : a ∈ f} ∪ {(1, i, j−a) : a ∈ g}` (`rows(False)`). -/
def chk (f g : Finset G) (i j : G) : Finset (Qubit G) :=
  (f.image fun a => (i + a, j)).disjSum (g.image fun a => (i, j - a))

/-- `bnd(i,j) = {(0, i, j+a) : a ∈ g} ∪ {(1, i−a, j) : a ∈ f}` (`rows(True)`). -/
def bnd (f g : Finset G) (i j : G) : Finset (Qubit G) :=
  (g.image fun a => (i, j + a)).disjSum (f.image fun a => (i - a, j))

/-- The `chk` rows as a family indexed by `(i, j)`. -/
def chkRow (f g : Finset G) (p : G × G) : Finset (Qubit G) := chk f g p.1 p.2

/-- The `bnd` rows as a family indexed by `(i, j)`. -/
def bndRow (f g : Finset G) (p : G × G) : Finset (Qubit G) := bnd f g p.1 p.2

theorem inl_mem_chk {f g : Finset G} {i j r c : G} :
    (Sum.inl (r, c) : Qubit G) ∈ chk f g i j ↔ c = j ∧ r - i ∈ f := by
  unfold chk
  rw [Finset.inl_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, by rw [add_sub_cancel_left]; exact ha⟩
  · rintro ⟨rfl, h⟩
    exact ⟨r - i, h, by rw [add_sub_cancel]⟩

theorem inr_mem_chk {f g : Finset G} {i j r c : G} :
    (Sum.inr (r, c) : Qubit G) ∈ chk f g i j ↔ r = i ∧ j - c ∈ g := by
  unfold chk
  rw [Finset.inr_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, by rw [sub_sub_cancel]; exact ha⟩
  · rintro ⟨rfl, h⟩
    exact ⟨j - c, h, by rw [sub_sub_cancel]⟩

theorem inl_mem_bnd {f g : Finset G} {i j r c : G} :
    (Sum.inl (r, c) : Qubit G) ∈ bnd f g i j ↔ r = i ∧ c - j ∈ g := by
  unfold bnd
  rw [Finset.inl_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, by rw [add_sub_cancel_left]; exact ha⟩
  · rintro ⟨rfl, h⟩
    exact ⟨c - j, h, by rw [add_sub_cancel]⟩

theorem inr_mem_bnd {f g : Finset G} {i j r c : G} :
    (Sum.inr (r, c) : Qubit G) ∈ bnd f g i j ↔ c = j ∧ i - r ∈ f := by
  unfold bnd
  rw [Finset.inr_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, by rw [sub_sub_cancel]; exact ha⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i - r, h, by rw [sub_sub_cancel]⟩

/-- Every `chk` row has `|f| + |g|` distinct qubits. -/
theorem card_chk (f g : Finset G) (i j : G) : (chk f g i j).card = f.card + g.card := by
  unfold chk
  rw [Finset.card_disjSum, Finset.card_image_of_injective, Finset.card_image_of_injective]
  · intro a b h
    exact sub_right_injective (Prod.mk.inj h).2
  · intro a b h
    exact add_left_cancel (Prod.mk.inj h).1

/-- Every `bnd` row has `|f| + |g|` distinct qubits. -/
theorem card_bnd (f g : Finset G) (i j : G) : (bnd f g i j).card = f.card + g.card := by
  unfold bnd
  rw [Finset.card_disjSum, Finset.card_image_of_injective, Finset.card_image_of_injective,
    add_comm]
  · intro a b h
    exact sub_right_injective (Prod.mk.inj h).1
  · intro a b h
    exact add_left_cancel (Prod.mk.inj h).2

/-- **C3-R1, the computation.**  The syndrome bit of `chk(i,j)` on the support `(U, V)` is
the `(i,j)` entry of `A U + V B` with `A = circ f`, `B = circ g`. -/
theorem parityOn_chk (f g : Finset G) (i j : G) (x : Qubit G → ZMod 2) :
    parityOn (chk f g i j) x = (circ f * blkU x + blkV x * circ g) i j := by
  unfold parityOn chk
  rw [Finset.sum_disjSum, Finset.sum_image, Finset.sum_image, Matrix.add_apply, circ_mul_apply,
    mul_circ_apply]
  · rfl
  · intro a _ b _ h
    exact sub_right_injective (Prod.mk.inj h).2
  · intro a _ b _ h
    exact add_left_cancel (Prod.mk.inj h).1

/-- **C3-R1.**  Zero syndrome on all `chk` rows ⇔ `A U + V B = 0` with `A = circ f`,
`B = circ g`. -/
theorem kerOf_chkRow (f g : Finset G) : kerOf (chkRow f g) = cycles (circ f) (circ g) := by
  ext x
  constructor
  · intro h
    show circ f * blkU x + blkV x * circ g = 0
    ext i j
    rw [← parityOn_chk, Matrix.zero_apply]
    exact h (i, j)
  · intro h p
    show parityOn (chk f g p.1 p.2) x = 0
    rw [parityOn_chk, mem_cycles.1 h, Matrix.zero_apply]

/-- `bnd(i,j) = (E_ij B, A E_ij)` with `E_ij` the matrix unit. -/
theorem indicator_bnd (f g : Finset G) (i j : G) :
    indicator (bnd f g i j) = bdyMap (circ f) (circ g) (Matrix.single i j 1) := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨r, c⟩
  · show (if (Sum.inl (r, c) : Qubit G) ∈ bnd f g i j then (1 : ZMod 2) else 0)
      = (Matrix.single i j 1 * circ g : Matrix G G (ZMod 2)) r c
    rw [mul_circ_apply]
    by_cases h : r = i ∧ c - j ∈ g
    · obtain ⟨rfl, hg⟩ := h
      rw [ite_eq_left (inl_mem_bnd.2 ⟨rfl, hg⟩), Finset.sum_eq_single_of_mem (c - j) hg]
      · rw [Matrix.single_apply, ite_eq_left]
        exact ⟨rfl, (sub_sub_cancel c j).symm⟩
      · intro a _ ha
        rw [Matrix.single_apply, ite_eq_right]
        rintro ⟨_, h2⟩
        apply ha
        rw [h2, sub_sub_cancel]
    · rw [ite_eq_right (fun hm => h (inl_mem_bnd.1 hm))]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      rw [Matrix.single_apply, ite_eq_right]
      rintro ⟨h1, h2⟩
      apply h
      refine ⟨h1.symm, ?_⟩
      rw [h2, sub_sub_cancel]
      exact ha
  · show (if (Sum.inr (r, c) : Qubit G) ∈ bnd f g i j then (1 : ZMod 2) else 0)
      = (circ f * Matrix.single i j 1 : Matrix G G (ZMod 2)) r c
    rw [circ_mul_apply]
    by_cases h : c = j ∧ i - r ∈ f
    · obtain ⟨rfl, hf⟩ := h
      rw [ite_eq_left (inr_mem_bnd.2 ⟨rfl, hf⟩), Finset.sum_eq_single_of_mem (i - r) hf]
      · rw [Matrix.single_apply, ite_eq_left]
        exact ⟨(add_sub_cancel r i).symm, rfl⟩
      · intro a _ ha
        rw [Matrix.single_apply, ite_eq_right]
        rintro ⟨h2, _⟩
        apply ha
        rw [h2, add_sub_cancel_left]
    · rw [ite_eq_right (fun hm => h (inr_mem_bnd.1 hm))]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      rw [Matrix.single_apply, ite_eq_right]
      rintro ⟨h1, h2⟩
      apply h
      refine ⟨h2.symm, ?_⟩
      rw [h1, add_sub_cancel_left]
      exact ha

/-- **C3-R2.**  The row space of the `bnd` rows is `{(S B, A S)}` with `A = circ f`,
`B = circ g`. -/
theorem rowSpace_bndRow (f g : Finset G) : rowSpace (bndRow f g) = bdys (circ f) (circ g) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨p, rfl⟩
    show indicator (bnd f g p.1 p.2) ∈ bdys (circ f) (circ g)
    rw [indicator_bnd]
    exact mem_bdys_iff_exists_bdyMap.2 ⟨_, rfl⟩
  · intro x hx
    obtain ⟨S, rfl⟩ := mem_bdys_iff_exists_bdyMap.1 hx
    have hS := Matrix.matrix_eq_sum_single S
    rw [hS, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rcases zmod2_cases (S i j) with h | h
    · rw [h, Matrix.single_zero, map_zero]
      exact Submodule.zero_mem _
    · rw [h, ← indicator_bnd]
      exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- The commutation condition `hx · hzᵀ = 0` holds in the model (not checked by the
program and not needed: it is automatic). -/
theorem chk_comm_bnd (f g : Finset G) (p p' : G × G) :
    parityOn (chkRow f g p) (indicator (bndRow f g p')) = 0 := by
  have h1 : indicator (bndRow f g p') ∈ rowSpace (bndRow f g) :=
    Submodule.subset_span ⟨p', rfl⟩
  rw [rowSpace_bndRow] at h1
  have h2 := bdys_le_cycles _ _ h1
  rw [← kerOf_chkRow] at h2
  exact h2 p

/-! ### Sector X: the coordinate transposition -/

/-- The coordinate transposition `(b, i, j) ↦ (b, j, i)` (product.py:85–88). -/
def tau : Equiv.Perm (Qubit G) where
  toFun := Sum.map Prod.swap Prod.swap
  invFun := Sum.map Prod.swap Prod.swap
  left_inv := by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rfl
  right_inv := by rintro (⟨a, b⟩ | ⟨a, b⟩) <;> rfl

theorem tau_tau (q : Qubit G) : tau (tau q) = q := by
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

/-- Transposing a `chk` row of `M(f,g)` gives a `bnd` row of `M(g,f)`. -/
theorem map_tau_chk (f g : Finset G) (i j : G) :
    (chk f g i j).map (tau (G := G)).toEmbedding = bnd g f j i := by
  ext q
  rw [Finset.mem_map_equiv]
  rcases q with ⟨r, c⟩ | ⟨r, c⟩
  · show (Sum.inl (c, r) : Qubit G) ∈ chk f g i j ↔ _
    rw [inl_mem_chk, inl_mem_bnd]
  · show (Sum.inr (c, r) : Qubit G) ∈ chk f g i j ↔ _
    rw [inr_mem_chk, inr_mem_bnd]

/-- Transposing a `bnd` row of `M(f,g)` gives a `chk` row of `M(g,f)`: in sector X the
program extracts `f' = g`, `g' = f`. -/
theorem map_tau_bnd (f g : Finset G) (i j : G) :
    (bnd f g i j).map (tau (G := G)).toEmbedding = chk g f j i := by
  ext q
  rw [Finset.mem_map_equiv]
  rcases q with ⟨r, c⟩ | ⟨r, c⟩
  · show (Sum.inl (c, r) : Qubit G) ∈ bnd f g i j ↔ _
    rw [inl_mem_bnd, inl_mem_chk]
  · show (Sum.inr (c, r) : Qubit G) ∈ bnd f g i j ↔ _
    rw [inr_mem_bnd, inr_mem_chk]

/-! ### C5-R14: with `|f|`, `|g|` odd every zero-syndrome support is even -/

theorem sum_add_shift_of_odd {F : Finset G} (hF : Odd F.card) (φ : G → ZMod 2) :
    ∑ i, ∑ a ∈ F, φ (i + a) = ∑ i, φ i := by
  rw [Finset.sum_comm]
  have h : ∀ a ∈ F, ∑ i, φ (i + a) = ∑ i, φ i := fun a _ =>
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    ZMod.natCast_eq_one_iff_odd.2 hF, one_mul]

theorem sum_sub_shift_of_odd {F : Finset G} (hF : Odd F.card) (φ : G → ZMod 2) :
    ∑ i, ∑ a ∈ F, φ (i - a) = ∑ i, φ i := by
  rw [Finset.sum_comm]
  have h : ∀ a ∈ F, ∑ i, φ (i - a) = ∑ i, φ i := fun a _ =>
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    ZMod.natCast_eq_one_iff_odd.2 hF, one_mul]

/-- Summing all `m²` syndrome bits of a zero-syndrome support gives its weight modulo 2. -/
theorem sum_eq_zero_of_mem_cycles {f g : Finset G} (hf : Odd f.card) (hg : Odd g.card)
    {x : Qubit G → ZMod 2} (hx : x ∈ cycles (circ f) (circ g)) : ∑ q, x q = 0 := by
  have h0 : ∑ j, ∑ i, (circ f * blkU x) i j + ∑ i, ∑ j, (blkV x * circ g) i j = 0 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    have h1 := Matrix.ext_iff.2 (mem_cycles.1 hx) i j
    rw [Matrix.add_apply, Matrix.zero_apply] at h1
    exact h1
  have hU : ∑ j, ∑ i, (circ f * blkU x) i j = ∑ j, ∑ i, blkU x i j := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← sum_add_shift_of_odd hf (fun i => blkU x i j)]
    exact Finset.sum_congr rfl (fun i _ => circ_mul_apply f (blkU x) i j)
  have hV : ∑ i, ∑ j, (blkV x * circ g) i j = ∑ i, ∑ j, blkV x i j := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← sum_sub_shift_of_odd hg (fun j => blkV x i j)]
    exact Finset.sum_congr rfl (fun j _ => mul_circ_apply g (blkV x) i j)
  rw [hU, hV, Finset.sum_comm] at h0
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h0

/-- **C5-R14.**  If `|f|` and `|g|` are odd, the all-ones vector is a check. -/
theorem isCheck_ones {f g : Finset G} (hf : Odd f.card) (hg : Odd g.card) :
    IsCheck (cycles (circ f) (circ g)) (fun _ => 1) := by
  intro w hw
  unfold dot
  simp only [one_mul]
  exact sum_eq_zero_of_mem_cycles hf hg hw

end Circulant

/-! ## 3. Input ↔ model: what the program's two set tests give -/

section Model

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {N : Type*} [Fintype N] [DecidableEq N]

theorem map_refl' (s : Finset N) : s.map (Equiv.refl N).toEmbedding = s := by
  ext q
  simp

theorem map_trans' {N' N'' : Type*} (e : N ≃ N') (σ : N' ≃ N'') (s : Finset N) :
    s.map (e.trans σ).toEmbedding = (s.map e.toEmbedding).map σ.toEmbedding := by
  rw [Finset.map_map]
  rfl

/-- **What `product.py` verifies about its input in one sector** (product.py:114–119 and
140–149), for a numbering `e` of the qubits and shift sets `f`, `g`:

* `checks_eq` — the set of syndrome rows equals the set of `chk` rows (line 114);
* `stabs_sub` — every stabilizer row is a `bnd` row (line 118);
* `stabs_span` — every `bnd` row lies in the span of the supplied stabilizer rows
  (line 142 false, or 143–147 finding no row outside the span).

`f g : Finset G` encodes the reviewer's hypothesis (H-rep): the shift lists have no
repeated element.  These three facts are checked by the program on the input, at run time;
they are hypotheses here. -/
structure IsProductModel {ι κ : Type*} (e : Qubit G ≃ N) (f g : Finset G)
    (checks : ι → Finset N) (stabs : κ → Finset N) : Prop where
  checks_eq : Set.range checks = Set.range fun p : G × G => (chkRow f g p).map e.toEmbedding
  stabs_sub : Set.range stabs ⊆ Set.range fun p : G × G => (bndRow f g p).map e.toEmbedding
  stabs_span : ∀ p : G × G, indicator ((bndRow f g p).map e.toEmbedding) ∈ rowSpace stabs

namespace IsProductModel

variable {ι κ : Type*} {e : Qubit G ≃ N} {f g : Finset G} {checks : ι → Finset N}
  {stabs : κ → Finset N}

/-- **C3-R1 for the input.**  `v` has zero syndrome iff its blocks satisfy `A U + V B = 0`
with `A = circ f`, `B = circ g`. -/
theorem mem_kerOf (h : IsProductModel e f g checks stabs) (v : N → ZMod 2) :
    v ∈ kerOf checks ↔ relabel e.symm v ∈ cycles (circ f) (circ g) := by
  rw [kerOf_eq_of_range_eq h.checks_eq, ← kerOf_chkRow f g, ← relabel_mem_kerOf e (chkRow f g),
    relabel_relabel_symm]

/-- **C3-R2 for the input.**  `v` is in the stabilizer row space iff its blocks are
`(S B, A S)` for some `S`. -/
theorem mem_rowSpace (h : IsProductModel e f g checks stabs) (v : N → ZMod 2) :
    v ∈ rowSpace stabs ↔ relabel e.symm v ∈ bdys (circ f) (circ g) := by
  rw [rowSpace_eq_of_subset_of_mem h.stabs_sub h.stabs_span, ← rowSpace_bndRow f g,
    ← relabel_mem_rowSpace e (bndRow f g), relabel_relabel_symm]

/-- `hx · hzᵀ = 0` follows from the two set tests; the program need not check it. -/
theorem comm (h : IsProductModel e f g checks stabs) (i : ι) (k : κ) :
    parityOn (checks i) (indicator (stabs k)) = 0 := by
  have h1 : indicator (stabs k) ∈ rowSpace stabs := Submodule.subset_span ⟨k, rfl⟩
  have h2 := bdys_le_cycles _ _ ((h.mem_rowSpace _).1 h1)
  exact (h.mem_kerOf _).2 h2 i

/-- **C3-R1 + C3-R2 + C3-R6: the lower bound of one sector**, with the program's guards.
`dA` bounds `ker (circ f)` (needed only if `ker (circ g) ≠ 0`) and `dB` bounds the left
kernel of `circ g`, i.e. `ker (circ g)ᵀ` (needed only if the left kernel of `circ f` is
nonzero).  Both numbers are computed by the program. -/
theorem min_le_wt (h : IsProductModel e f g checks stabs) (dA dB : ℕ)
    (hdA : (∃ c : G → ZMod 2, c ≠ 0 ∧ circ g *ᵥ c = 0) →
      ∀ x : G → ZMod 2, x ≠ 0 → circ f *ᵥ x = 0 → dA ≤ wt x)
    (hdB : (∃ c : G → ZMod 2, c ≠ 0 ∧ c ᵥ* circ f = 0) →
      ∀ y : G → ZMod 2, y ≠ 0 → y ᵥ* circ g = 0 → dB ≤ wt y)
    (v : N → ZMod 2) (hv : v ∈ kerOf checks) (hns : v ∉ rowSpace stabs) : min dA dB ≤ wt v := by
  have hl : (hgp (circ f) (circ g)).IsLogical (relabel e.symm v) :=
    ⟨(h.mem_kerOf v).1 hv, fun hc => hns ((h.mem_rowSpace v).2 hc)⟩
  have h1 := min_le_wt_of_logical (circ f) (circ g) dA dB hdA hdB hl
  rwa [wt_relabel] at h1

/-- The bound exactly as code3's `product.py` computes it (lines 124–129): the two
candidates are the lightest words of `kernel(circulant(f))` and of
`kernel(circulant([-a for a in g]))`. -/
theorem min_le_wt_neg (h : IsProductModel e f g checks stabs) (dA dB : ℕ)
    (hdA : ∀ x : G → ZMod 2, x ≠ 0 → circ f *ᵥ x = 0 → dA ≤ wt x)
    (hdB : ∀ y : G → ZMod 2, y ≠ 0 → circ (g.image Neg.neg) *ᵥ y = 0 → dB ≤ wt y)
    (v : N → ZMod 2) (hv : v ∈ kerOf checks) (hns : v ∉ rowSpace stabs) : min dA dB ≤ wt v :=
  h.min_le_wt dA dB (fun _ => hdA)
    (fun _ y hy0 hy => hdB y hy0 (by rw [circ_neg_mulVec]; exact hy)) v hv hns

/-- The bound as code5's `product.py` computes it (lines 133–144): both candidates come
from `ker (circ f)` and `ker (circ g)`, the transposes being handled by reversal (C5-R7). -/
theorem le_wt (h : IsProductModel e f g checks stabs) (d : ℕ)
    (hf : ∀ x : G → ZMod 2, x ≠ 0 → circ f *ᵥ x = 0 → d ≤ wt x)
    (hg : ∀ x : G → ZMod 2, x ≠ 0 → circ g *ᵥ x = 0 → d ≤ wt x)
    (v : N → ZMod 2) (hv : v ∈ kerOf checks) (hns : v ∉ rowSpace stabs) : d ≤ wt v := by
  have h1 := h.min_le_wt d d (fun _ => hf) (fun _ => leftKer_bound_of_ker_bound g d hg) v hv hns
  rwa [min_self] at h1

/-- **C3-R10 for the input, column witness.**  A nonzero word `a` of `ker (circ f)`, placed
in a column `j` with `c j ≠ 0` for some `c ∈ ker (circ g)`, is a logical of weight `wt a`. -/
theorem exists_logical_col (h : IsProductModel e f g checks stabs) {a c : G → ZMod 2}
    (ha : circ f *ᵥ a = 0) (ha0 : a ≠ 0) (hc : circ g *ᵥ c = 0) (hc0 : c ≠ 0) :
    ∃ v, v ∈ kerOf checks ∧ v ∉ rowSpace stabs ∧ wt v = wt a := by
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    apply hc0
    funext j
    by_contra hj
    exact hcon ⟨j, hj⟩
  have hl := colVec_isLogical (circ f) (circ g) ha ha0 hc hj
  refine ⟨relabel e (colVec a j), ?_, ?_, ?_⟩
  · rw [h.mem_kerOf, relabel_symm_relabel]
    exact hl.1
  · rw [h.mem_rowSpace, relabel_symm_relabel]
    exact hl.2
  · rw [wt_relabel, wt_colVec]

/-- **C3-R10 for the input, row witness.**  A nonzero word `t` of the left kernel of
`circ g`, placed in a row `i` with `h' i ≠ 0` for some `h'` in the left kernel of `circ f`,
is a logical of weight `wt t`. -/
theorem exists_logical_row (h : IsProductModel e f g checks stabs) {t h' : G → ZMod 2}
    (ht : t ᵥ* circ g = 0) (ht0 : t ≠ 0) (hh : h' ᵥ* circ f = 0) (hh0 : h' ≠ 0) :
    ∃ v, v ∈ kerOf checks ∧ v ∉ rowSpace stabs ∧ wt v = wt t := by
  obtain ⟨i, hi⟩ : ∃ i, h' i ≠ 0 := by
    by_contra hcon
    apply hh0
    funext i
    by_contra hi
    exact hcon ⟨i, hi⟩
  have hl := rowVec_isLogical (circ f) (circ g) ht ht0 hh hi
  refine ⟨relabel e (rowVec t i), ?_, ?_, ?_⟩
  · rw [h.mem_kerOf, relabel_symm_relabel]
    exact hl.1
  · rw [h.mem_rowSpace, relabel_symm_relabel]
    exact hl.2
  · rw [wt_relabel, wt_rowVec]

/-- **C5-R14.**  If `|f|` and `|g|` are odd, every zero-syndrome support has even weight. -/
theorem even_wt (h : IsProductModel e f g checks stabs) (hf : Odd f.card) (hg : Odd g.card)
    {v : N → ZMod 2} (hv : v ∈ kerOf checks) : Even (wt v) := by
  have h1 := even_wt_of_ones_check (isCheck_ones hf hg) ((h.mem_kerOf v).1 hv)
  rwa [wt_relabel] at h1

/-- **C5-R14, consequence.**  "No logical of weight ≤ c" is equivalent to "no logical of
weight ≤ c − (c mod 2)": lowering an odd cutoff by one (code5 product.py:122–124) changes
nothing. -/
theorem cutoff_parity (h : IsProductModel e f g checks stabs) (hf : Odd f.card)
    (hg : Odd g.card) (c : ℕ) :
    (∀ v, v ∈ kerOf checks → v ∉ rowSpace stabs → c < wt v) ↔
      (∀ v, v ∈ kerOf checks → v ∉ rowSpace stabs → c - c % 2 < wt v) := by
  constructor
  · intro H v hv hns
    have := H v hv hns
    omega
  · intro H v hv hns
    have h1 := H v hv hns
    obtain ⟨k, hk⟩ := h.even_wt hf hg hv
    omega

/-- Relabelling the input rows by a bijection `σ` of the qubits (for a permutation: the
program's `orient`) keeps the model property, with the numbering composed with `σ`. -/
theorem map (h : IsProductModel e f g checks stabs) {N' : Type*} [Fintype N'] [DecidableEq N']
    (σ : N ≃ N') :
    IsProductModel (e.trans σ) f g (fun k => (checks k).map σ.toEmbedding)
      (fun k => (stabs k).map σ.toEmbedding) where
  checks_eq := by
    ext s
    constructor
    · rintro ⟨k, rfl⟩
      have h1 : checks k ∈ Set.range checks := Set.mem_range_self k
      rw [h.checks_eq] at h1
      obtain ⟨p, hp⟩ := h1
      refine ⟨p, ?_⟩
      show (chkRow f g p).map (e.trans σ).toEmbedding = (checks k).map σ.toEmbedding
      rw [map_trans']
      exact congrArg (fun t => t.map σ.toEmbedding) hp
    · rintro ⟨p, rfl⟩
      have h1 : (chkRow f g p).map e.toEmbedding ∈ Set.range checks := by
        rw [h.checks_eq]
        exact ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      show (checks k).map σ.toEmbedding = (chkRow f g p).map (e.trans σ).toEmbedding
      rw [map_trans']
      exact congrArg (fun t => t.map σ.toEmbedding) hk
  stabs_sub := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨p, hp⟩ := h.stabs_sub (Set.mem_range_self k)
    refine ⟨p, ?_⟩
    show (bndRow f g p).map (e.trans σ).toEmbedding = (stabs k).map σ.toEmbedding
    rw [map_trans']
    exact congrArg (fun t => t.map σ.toEmbedding) hp
  stabs_span := fun p => by
    rw [map_trans', ← relabel_indicator, relabel_mem_rowSpace]
    exact h.stabs_span p

end IsProductModel

/-- **C3-R11 for the input.**  If the supplied stabilizer rows are `bnd` rows but span less
than all of them, some `bnd` row that was not supplied is a zero-syndrome support outside
the supplied span: a logical of weight `|f| + |g|` of the reduced code. -/
theorem exists_missing_generator {ι κ : Type*} {e : Qubit G ≃ N} {f g : Finset G}
    {checks : ι → Finset N} {stabs : κ → Finset N}
    (hchk : Set.range checks = Set.range fun p : G × G => (chkRow f g p).map e.toEmbedding)
    (hsub : Set.range stabs ⊆ Set.range fun p : G × G => (bndRow f g p).map e.toEmbedding)
    (hne : rowSpace stabs ≠ rowSpace (fun p : G × G => (bndRow f g p).map e.toEmbedding)) :
    ∃ p : G × G, (bndRow f g p).map e.toEmbedding ∉ Set.range stabs ∧
      indicator ((bndRow f g p).map e.toEmbedding) ∈ kerOf checks ∧
      indicator ((bndRow f g p).map e.toEmbedding) ∉ rowSpace stabs ∧
      wt (indicator ((bndRow f g p).map e.toEmbedding)) = f.card + g.card := by
  obtain ⟨p, hp1, hp2⟩ := exists_generator_not_mem hsub hne
  refine ⟨p, hp1, ?_, hp2, ?_⟩
  · rw [kerOf_eq_of_range_eq hchk, ← relabel_indicator, relabel_mem_kerOf, kerOf_chkRow]
    apply bdys_le_cycles
    rw [← rowSpace_bndRow]
    exact Submodule.subset_span ⟨p, rfl⟩
  · rw [wt_indicator, Finset.card_map]
    exact card_bnd f g p.1 p.2

/-- **C3-R12 for the input.**  Using only the syndrome-side test: every nonzero
zero-syndrome support has weight at least
`min (d (ker circ f)) (d (left kernel of circ g)) (δ(ker circ g) + δ(left kernel of circ f))`.
`KB`, `KA` are the program's kernel bases `ker_b`, `ker_at`. -/
theorem min_le_wt_of_ne_zero {ι : Type*} {e : Qubit G ≃ N} {f g : Finset G}
    {checks : ι → Finset N}
    (hchk : Set.range checks = Set.range fun p : G × G => (chkRow f g p).map e.toEmbedding)
    (dA dB : ℕ) (KB KA : Set (G → ZMod 2))
    (hKB : ∀ c ∈ KB, circ g *ᵥ c = 0) (hKA : ∀ h ∈ KA, h ᵥ* circ f = 0)
    (hdA : ∀ x : G → ZMod 2, x ≠ 0 → circ f *ᵥ x = 0 → dA ≤ wt x)
    (hdB : ∀ y : G → ZMod 2, y ≠ 0 → y ᵥ* circ g = 0 → dB ≤ wt y)
    (v : N → ZMod 2) (hv : v ∈ kerOf checks) (hv0 : v ≠ 0) :
    min (min dA dB) (delta KB + delta KA) ≤ wt v := by
  have h1 : relabel e.symm v ∈ cycles (circ f) (circ g) := by
    rw [← kerOf_chkRow f g, ← relabel_mem_kerOf e (chkRow f g), relabel_relabel_symm,
      ← kerOf_eq_of_range_eq hchk]
    exact hv
  have h2 : relabel e.symm v ≠ 0 := by
    intro h0
    apply hv0
    rw [← relabel_relabel_symm e v, h0]
    rfl
  have h3 := min_le_wt_of_cycle' (circ f) (circ g) dA dB KB KA hKB hKA hdA hdB h1 h2
  rwa [wt_relabel] at h3

/-! ### The model itself passes the test in both sectors -/

/-- Sector Z of the model `M(f,g)`: checks `chk`, stabilizers `bnd`, shifts `(f, g)`. -/
theorem model_Z (f g : Finset G) :
    IsProductModel (Equiv.refl (Qubit G)) f g (chkRow f g) (bndRow f g) :=
  have h1 : (fun p : G × G => (chkRow f g p).map (Equiv.refl (Qubit G)).toEmbedding)
      = chkRow f g := funext fun _ => map_refl' _
  have h2 : (fun p : G × G => (bndRow f g p).map (Equiv.refl (Qubit G)).toEmbedding)
      = bndRow f g := funext fun _ => map_refl' _
  ⟨by rw [h1], by rw [h2], fun p => by
    rw [map_refl']
    exact Submodule.subset_span ⟨p, rfl⟩⟩

/-- **Sector X of the model `M(f,g)`** (checks `bnd`, stabilizers `chk`): read through the
coordinate transposition it is the product model with shifts `(g, f)`.  This is the
reviewer's "f′ = g, g′ = f", proved rather than derived on paper. -/
theorem model_X (f g : Finset G) :
    IsProductModel (tau (G := G)) g f (bndRow f g) (chkRow f g) where
  checks_eq := by
    have h1 : (fun p : G × G => (chkRow g f p).map (tau (G := G)).toEmbedding)
        = fun p => bndRow f g p.swap := funext fun p => map_tau_chk g f p.1 p.2
    rw [h1]
    ext s
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.swap, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.swap, rfl⟩
  stabs_sub := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.swap, map_tau_bnd g f p.2 p.1⟩
  stabs_span := fun p => by
    have h1 : (bndRow g f p).map (tau (G := G)).toEmbedding = chkRow f g p.swap :=
      map_tau_bnd g f p.1 p.2
    rw [h1]
    exact Submodule.subset_span ⟨p.swap, rfl⟩

/-- **Sector Z of the model: `d_Z ≥ min (d (ker A)) (d (ker Bᵀ))`**, `A = circ f`,
`B = circ g` (first row of the reviewer's sector table). -/
theorem model_dZ (f g : Finset G) (dA dBt : ℕ)
    (hdA : ∀ x : G → ZMod 2, x ≠ 0 → circ f *ᵥ x = 0 → dA ≤ wt x)
    (hdBt : ∀ y : G → ZMod 2, y ≠ 0 → (circ g)ᵀ *ᵥ y = 0 → dBt ≤ wt y) :
    ∀ v, v ∈ kerOf (chkRow f g) → v ∉ rowSpace (bndRow f g) → min dA dBt ≤ wt v :=
  (model_Z f g).min_le_wt dA dBt (fun _ => hdA)
    (fun _ y hy0 hy => hdBt y hy0 (by rw [Matrix.mulVec_transpose]; exact hy))

/-- **Sector X of the model: `d_X ≥ min (d (ker B)) (d (ker Aᵀ))`** (second row of the
reviewer's sector table): the roles of `A` and `B` are exchanged, and it is again the
transpose of the SECOND matrix whose kernel enters. -/
theorem model_dX (f g : Finset G) (dB dAt : ℕ)
    (hdB : ∀ x : G → ZMod 2, x ≠ 0 → circ g *ᵥ x = 0 → dB ≤ wt x)
    (hdAt : ∀ y : G → ZMod 2, y ≠ 0 → (circ f)ᵀ *ᵥ y = 0 → dAt ≤ wt y) :
    ∀ v, v ∈ kerOf (bndRow f g) → v ∉ rowSpace (chkRow f g) → min dB dAt ≤ wt v :=
  (model_X f g).min_le_wt dB dAt (fun _ => hdB)
    (fun _ y hy0 hy => hdAt y hy0 (by rw [Matrix.mulVec_transpose]; exact hy))

/-- **Both sectors of an input that passes the program's tests.**  `σ` is the relabelling
applied in sector X (`transpose`, product.py:85–92), `(f, g)` the shifts found in sector Z
and `(f', g')` those found in sector X.  The four kernel bounds are computed by the
program; with the reversal rule (C5-R7) they give `d ≤ wt v` for every logical of either
type. -/
theorem lower_bound_both_sectors {ι κ : Type*} (e : Qubit G ≃ N) (σ : Equiv.Perm N)
    (f g f' g' : Finset G) (hx : ι → Finset N) (hz : κ → Finset N)
    (hZ : IsProductModel e f g hx hz)
    (hX : IsProductModel e f' g' (fun k => (hz k).map σ.toEmbedding)
      (fun k => (hx k).map σ.toEmbedding))
    (d : ℕ)
    (hf : ∀ x : G → ZMod 2, x ≠ 0 → circ f *ᵥ x = 0 → d ≤ wt x)
    (hg : ∀ x : G → ZMod 2, x ≠ 0 → circ g *ᵥ x = 0 → d ≤ wt x)
    (hf' : ∀ x : G → ZMod 2, x ≠ 0 → circ f' *ᵥ x = 0 → d ≤ wt x)
    (hg' : ∀ x : G → ZMod 2, x ≠ 0 → circ g' *ᵥ x = 0 → d ≤ wt x) :
    (∀ v, v ∈ kerOf hx → v ∉ rowSpace hz → d ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz → v ∉ rowSpace hx → d ≤ wt v) :=
  ⟨hZ.le_wt d hf hg, bound_of_relabelled σ hz hx d (hX.le_wt d hf' hg')⟩

/-- **Attainment in both sectors**: a nonzero kernel word of the first shift set, given a
nonzero kernel word of the second, is realised as a logical of the same weight. -/
theorem upper_bound_both_sectors {ι κ : Type*} (e : Qubit G ≃ N) (σ : Equiv.Perm N)
    (f g f' g' : Finset G) (hx : ι → Finset N) (hz : κ → Finset N)
    (hZ : IsProductModel e f g hx hz)
    (hX : IsProductModel e f' g' (fun k => (hz k).map σ.toEmbedding)
      (fun k => (hx k).map σ.toEmbedding))
    {a c a' c' : G → ZMod 2}
    (ha : circ f *ᵥ a = 0) (ha0 : a ≠ 0) (hc : circ g *ᵥ c = 0) (hc0 : c ≠ 0)
    (ha' : circ f' *ᵥ a' = 0) (ha0' : a' ≠ 0) (hc' : circ g' *ᵥ c' = 0) (hc0' : c' ≠ 0) :
    (∃ v, v ∈ kerOf hx ∧ v ∉ rowSpace hz ∧ wt v = wt a) ∧
      (∃ v, v ∈ kerOf hz ∧ v ∉ rowSpace hx ∧ wt v = wt a') :=
  ⟨hZ.exists_logical_col ha ha0 hc hc0,
    exists_of_relabelled σ hz hx (wt a') (hX.exists_logical_col ha' ha0' hc' hc0')⟩

end Model

/-! ## 4. The program's numbering `q = b·m² + m·i + j` and its `transpose` -/

section Numbering

variable (m : ℕ) [NeZero m]

/-- The program's qubit number `q = b·m² + m·i + j` (product.py:103–112). -/
def qnum : Qubit (ZMod m) → ℕ
  | Sum.inl (i, j) => m * i.val + j.val
  | Sum.inr (i, j) => m * m + (m * i.val + j.val)

theorem lt_sq (i j : ZMod m) : m * i.val + j.val < m * m := by
  have hi := ZMod.val_lt i
  have hj := ZMod.val_lt j
  calc m * i.val + j.val < m * i.val + m := by omega
    _ = m * (i.val + 1) := by ring
    _ ≤ m * m := Nat.mul_le_mul_left m hi

theorem qnum_lt (q : Qubit (ZMod m)) : qnum m q < 2 * (m * m) := by
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · have h := lt_sq m i j
    show m * i.val + j.val < 2 * (m * m)
    omega
  · have h := lt_sq m i j
    show m * m + (m * i.val + j.val) < 2 * (m * m)
    omega

theorem pair_inj {i j i' j' : ZMod m} (h : m * i.val + j.val = m * i'.val + j'.val) :
    i = i' ∧ j = j' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hj := ZMod.val_lt j
  have hj' := ZMod.val_lt j'
  have h1 : (m * i.val + j.val) % m = j.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h2 : (m * i'.val + j'.val) % m = j'.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  have hjj : j.val = j'.val := by rw [← h1, ← h2, h]
  have h3 : m * i.val = m * i'.val := by omega
  have hii : i.val = i'.val := Nat.eq_of_mul_eq_mul_left hm h3
  exact ⟨ZMod.val_injective m hii, ZMod.val_injective m hjj⟩

theorem qnum_injective : Function.Injective (qnum m) := by
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) h
  · obtain ⟨rfl, rfl⟩ := pair_inj m h
    rfl
  · exfalso
    have h1 := lt_sq m i j
    have h' : m * i.val + j.val = m * m + (m * i'.val + j'.val) := h
    omega
  · exfalso
    have h1 := lt_sq m i' j'
    have h' : m * m + (m * i.val + j.val) = m * i'.val + j'.val := h
    omega
  · have h' : m * m + (m * i.val + j.val) = m * m + (m * i'.val + j'.val) := h
    obtain ⟨rfl, rfl⟩ := pair_inj m (Nat.add_left_cancel h')
    rfl

/-- The numbering is a bijection of the `2m²` structured qubits onto `{0, …, 2m² − 1}`. -/
noncomputable def enc : Qubit (ZMod m) ≃ Fin (2 * (m * m)) :=
  Equiv.ofBijective (fun q => ⟨qnum m q, qnum_lt m q⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => qnum_injective m (Fin.mk.inj h), by
        rw [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
        ring⟩)

theorem enc_val (q : Qubit (ZMod m)) : ((enc m q : Fin (2 * (m * m))) : ℕ) = qnum m q := rfl

/-- The program's `transpose(q)` (product.py:85–88): `b, k = divmod(q, m²)`,
`i, j = divmod(k, m)`, result `b·m² + j·m + i`. -/
def natT (q : ℕ) : ℕ := q / (m * m) * (m * m) + q % (m * m) % m * m + q % (m * m) / m

/-- The program's arithmetic `transpose` is the coordinate transposition `tau`. -/
theorem natT_qnum (q : Qubit (ZMod m)) : natT m (qnum m q) = qnum m (tau q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · have hlt := lt_sq m i j
    have hj := ZMod.val_lt j
    show natT m (m * i.val + j.val) = m * j.val + i.val
    unfold natT
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
      Nat.mul_add_div hm, Nat.div_eq_of_lt hj]
    ring
  · have hlt := lt_sq m i j
    have hj := ZMod.val_lt j
    have hmm : 0 < m * m := Nat.mul_pos hm hm
    show natT m (m * m + (m * i.val + j.val)) = m * m + (m * j.val + i.val)
    unfold natT
    rw [Nat.add_div_left _ hmm, Nat.add_mod_left, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div hm, Nat.div_eq_of_lt hj]
    ring

/-- The transposition as a permutation of the qubit numbers. -/
noncomputable def tauN : Equiv.Perm (Fin (2 * (m * m))) :=
  (enc m).symm.trans (tau.trans (enc m))

theorem tauN_enc (q : Qubit (ZMod m)) : tauN m (enc m q) = enc m (tau q) := by
  simp [tauN]

/-- `tauN` is the program's arithmetic `transpose` on every qubit number. -/
theorem tauN_val (n : Fin (2 * (m * m))) : ((tauN m n : Fin (2 * (m * m))) : ℕ) = natT m n := by
  obtain ⟨q, rfl⟩ := (enc m).surjective n
  rw [tauN_enc, enc_val, enc_val, natT_qnum]

theorem enc_trans_tauN : (enc m).trans (tauN m) = (tau (G := ZMod m)).trans (enc m) := by
  ext q
  simp [tauN]

/-- **The model written in the program's numbers passes the sector-Z test** with shifts
`(f, g)`. -/
theorem numbered_model_Z (f g : Finset (ZMod m)) :
    IsProductModel (enc m) f g (fun p : ZMod m × ZMod m => (chkRow f g p).map (enc m).toEmbedding)
      (fun p : ZMod m × ZMod m => (bndRow f g p).map (enc m).toEmbedding) :=
  ⟨rfl, le_refl _, fun p => Submodule.subset_span ⟨p, rfl⟩⟩

/-- **… and the sector-X test** (rows of `hz`, then of `hx`, sent through the program's
`transpose`) **with shifts `(g, f)`.** -/
theorem numbered_model_X (f g : Finset (ZMod m)) :
    IsProductModel (enc m) g f
      (fun p : ZMod m × ZMod m =>
        ((bndRow f g p).map (enc m).toEmbedding).map (tauN m).toEmbedding)
      (fun p : ZMod m × ZMod m =>
        ((chkRow f g p).map (enc m).toEmbedding).map (tauN m).toEmbedding) := by
  have h := ((model_X f g).map (enc m)).map (tauN m)
  have he : ((tau (G := ZMod m)).trans (enc m)).trans (tauN m) = enc m := by
    ext q
    simp [tauN, tau_tau]
  rw [he] at h
  exact h

end Numbering

/-! ## 5. code3 (m = 63, shifts {0,1,6}) and code5 (m = 85, shifts {0,1,16}) -/

section Instances

/-- The shift set of code3: `hx[0] = [0, 63, 378, 3969, 4026, 4031]` gives `f = [0,1,6]`,
`g = [0,6,1]`, the same set, in both sectors (read off by the reviewer, by hand). -/
def F3 : Finset (ZMod 63) := {0, 1, 6}

/-- The shift set of code5: `f = [0,1,16]`, `g = [0,16,1]`, in both sectors. -/
def F5 : Finset (ZMod 85) := {0, 1, 16}

theorem card_F3 : F3.card = 3 := by decide

theorem card_F5 : F5.card = 3 := by decide

/-- **code3, d = 32.**  Hypotheses, none of them re-proved here:

* `hZ`, `hX` — runtime-checked facts about the input (product.py:114–119 in sector Z and,
  after `transpose`, in sector X; equality of spans from 142–149): the rows of `hx`, `hz`
  are the model rows in the numbering `q = b·63² + 63·i + j`;
* `hmin` — computed by the program (`lightest`, product.py:51–59, on `kernel(circulant(f))`):
  every nonzero word of `ker circ {0,1,6}` has weight ≥ 32;
* `hatt` — computed by the program: a nonzero kernel word of weight 32 exists.

Conclusion: every X- and Z-type logical has weight ≥ 32, and both sectors contain a logical
of weight exactly 32. -/
theorem code3_distance {ι κ : Type*}
    (hx : ι → Finset (Fin (2 * (63 * 63)))) (hz : κ → Finset (Fin (2 * (63 * 63))))
    (hZ : IsProductModel (enc 63) F3 F3 hx hz)
    (hX : IsProductModel (enc 63) F3 F3 (fun k => (hz k).map (tauN 63).toEmbedding)
      (fun k => (hx k).map (tauN 63).toEmbedding))
    (hmin : ∀ x : ZMod 63 → ZMod 2, x ≠ 0 → circ F3 *ᵥ x = 0 → 32 ≤ wt x)
    (hatt : ∃ a : ZMod 63 → ZMod 2, a ≠ 0 ∧ circ F3 *ᵥ a = 0 ∧ wt a = 32) :
    (∀ v, v ∈ kerOf hx → v ∉ rowSpace hz → 32 ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz → v ∉ rowSpace hx → 32 ≤ wt v) ∧
      (∃ v, v ∈ kerOf hx ∧ v ∉ rowSpace hz ∧ wt v = 32) ∧
      (∃ v, v ∈ kerOf hz ∧ v ∉ rowSpace hx ∧ wt v = 32) := by
  obtain ⟨a, ha0, ha, hwa⟩ := hatt
  have hl := lower_bound_both_sectors (enc 63) (tauN 63) F3 F3 F3 F3 hx hz hZ hX 32
    hmin hmin hmin hmin
  have hu := upper_bound_both_sectors (enc 63) (tauN 63) F3 F3 F3 F3 hx hz hZ hX
    ha ha0 ha ha0 ha ha0 ha ha0
  rw [hwa] at hu
  exact ⟨hl.1, hl.2, hu.1, hu.2⟩

/-- **code5, d = 40.**  Same shape as `code3_distance`, with m = 85, shifts `{0,1,16}` and
the computed minimum weight 40 (`factor`, code5 product.py:133–137).  In addition every
zero-syndrome support of either type has even weight (C5-R14, `|f| = |g| = 3`). -/
theorem code5_distance {ι κ : Type*}
    (hx : ι → Finset (Fin (2 * (85 * 85)))) (hz : κ → Finset (Fin (2 * (85 * 85))))
    (hZ : IsProductModel (enc 85) F5 F5 hx hz)
    (hX : IsProductModel (enc 85) F5 F5 (fun k => (hz k).map (tauN 85).toEmbedding)
      (fun k => (hx k).map (tauN 85).toEmbedding))
    (hmin : ∀ x : ZMod 85 → ZMod 2, x ≠ 0 → circ F5 *ᵥ x = 0 → 40 ≤ wt x)
    (hatt : ∃ a : ZMod 85 → ZMod 2, a ≠ 0 ∧ circ F5 *ᵥ a = 0 ∧ wt a = 40) :
    (∀ v, v ∈ kerOf hx → v ∉ rowSpace hz → 40 ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz → v ∉ rowSpace hx → 40 ≤ wt v) ∧
      (∃ v, v ∈ kerOf hx ∧ v ∉ rowSpace hz ∧ wt v = 40) ∧
      (∃ v, v ∈ kerOf hz ∧ v ∉ rowSpace hx ∧ wt v = 40) ∧
      (∀ v, v ∈ kerOf hx → Even (wt v)) ∧ (∀ v, v ∈ kerOf hz → Even (wt v)) := by
  obtain ⟨a, ha0, ha, hwa⟩ := hatt
  have hl := lower_bound_both_sectors (enc 85) (tauN 85) F5 F5 F5 F5 hx hz hZ hX 40
    hmin hmin hmin hmin
  have hu := upper_bound_both_sectors (enc 85) (tauN 85) F5 F5 F5 F5 hx hz hZ hX
    ha ha0 ha ha0 ha ha0 ha ha0
  rw [hwa] at hu
  have hodd : Odd F5.card := by rw [card_F5]; decide
  refine ⟨hl.1, hl.2, hu.1, hu.2, fun v hv => hZ.even_wt hodd hodd hv, fun v hv => ?_⟩
  have h1 := hX.even_wt hodd hodd ((relabel_mem_kerOf (tauN 85) hz v).2 hv)
  rwa [wt_relabel] at h1

end Instances

/-! ## 6. `generic.py`: the bounded search (G-R1 … G-R5)

G-R2 is the shared `Sector.IsMinLogical.eq_zero_or_eq_of_supp_subset`, G-R3 the shared
`exists_new_qubit_of_odd_check`.  G-R5 is proved for a Lean model of the recursion
(`search_sound`, `search_complete`); its induction step is `search_step`. -/

section Generic

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **G-R1.**  Every nonzero support has a least qubit. -/
theorem exists_least_qubit [LinearOrder Q] {v : Q → ZMod 2} (hv : v ≠ 0) :
    ∃ q, v q ≠ 0 ∧ ∀ q', v q' ≠ 0 → q ≤ q' := by
  have hne : (supp v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => hv (eq_zero_of_supp_eq_empty h)
  exact ⟨(supp v).min' hne, mem_supp.1 (Finset.min'_mem _ hne),
    fun q' hq' => Finset.min'_le _ _ (mem_supp.2 hq')⟩

/-- G-R1, used in the search: a qubit of `v` outside a partial support that contains the
least qubit `root` is larger than `root`. -/
theorem root_lt_of_not_mem [LinearOrder Q] {v : Q → ZMod 2} {root : Q}
    (hroot : ∀ q', v q' ≠ 0 → root ≤ q') {P : Finset Q} (hrP : root ∈ P) {q : Q}
    (hqP : q ∉ P) (hvq : v q ≠ 0) : root < q :=
  lt_of_le_of_ne (hroot q hvq) (fun h => hqP (h ▸ hrP))

variable {ι : Type*} [Fintype ι]

/-- The syndrome of a support. -/
def syndrome (H : ι → Finset Q) (v : Q → ZMod 2) : ι → ZMod 2 := fun i => parityOn (H i) v

/-- The number of checks containing `q` (the weight of column `q`; `generic.py:11–15`). -/
def degree (H : ι → Finset Q) (q : Q) : ℕ := (univ.filter fun i => q ∈ H i).card

/-- A support of weight `w` violates at most `max_degree · w` checks. -/
theorem wt_syndrome_le (H : ι → Finset Q) (D : ℕ) (hD : ∀ q, degree H q ≤ D)
    (w : Q → ZMod 2) : wt (syndrome H w) ≤ D * wt w := by
  classical
  have hsub : supp (syndrome H w) ⊆ (supp w).biUnion (fun q => univ.filter fun i => q ∈ H i) := by
    intro i hi
    rw [mem_supp] at hi
    by_contra hcon
    apply hi
    show parityOn (H i) w = 0
    unfold parityOn
    apply Finset.sum_eq_zero
    intro q hq
    by_contra hwq
    apply hcon
    rw [Finset.mem_biUnion]
    exact ⟨q, mem_supp.2 hwq, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩⟩
  calc wt (syndrome H w)
      ≤ ((supp w).biUnion (fun q => univ.filter fun i => q ∈ H i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ supp w, (univ.filter fun i => q ∈ H i).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ supp w, D := Finset.sum_le_sum (fun q _ => hD q)
    _ = D * wt w := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        rfl

/-- **G-R4.**  Let `u` be a proper sub-support of a zero-syndrome `v` with `wt v ≤ cutoff`,
and `left = cutoff − wt u`.  Then `left ≥ 1` and the syndrome of `u` has weight at most
`max_degree · left`: the pruning test of `generic.py:38–40` never cuts such a node. -/
theorem syndrome_weight_bound (H : ι → Finset Q) (D : ℕ) (hD : ∀ q, degree H q ≤ D)
    {u v : Q → ZMod 2} (hv : v ∈ kerOf H) (hsub : supp u ⊆ supp v) (hne : u ≠ v)
    {cutoff : ℕ} (hcut : wt v ≤ cutoff) :
    1 ≤ cutoff - wt u ∧ wt (syndrome H u) ≤ D * (cutoff - wt u) := by
  have hw := wt_add_of_supp_subset hsub
  have hlt : wt u < wt v := by
    by_contra hge
    apply hne
    apply eq_of_supp_eq
    apply Finset.eq_of_subset_of_card_le hsub
    unfold wt at hge
    omega
  have hsyn : syndrome H u = syndrome H (v + u) := by
    funext i
    show parityOn (H i) u = parityOn (H i) (v + u)
    rw [parityOn_add, hv i, zero_add]
  have h1 := wt_syndrome_le H D hD (v + u)
  rw [← hsyn] at h1
  constructor
  · omega
  · calc wt (syndrome H u) ≤ D * wt (v + u) := h1
      _ ≤ D * (cutoff - wt u) := Nat.mul_le_mul_left D (by omega)

/-- **G-R5, the induction step.**  Let `v` be a minimum-weight logical of the sector with
zero-syndrome space `kerOf H`, and `P` a nonempty proper part of its support.  Then
(G-R2) `P` violates some check, and (G-R3) every check violated by `P` contains a qubit of
`v` outside `P`.  Together with `root_lt_of_not_mem` and `syndrome_weight_bound` this is the
step "the node `P` is not abandoned and one of its children is `P ∪ {q}` with `q ∈ v`". -/
theorem search_step {C : Sector Q} (H : ι → Finset Q) (hK : C.K = kerOf H) {v : Q → ZMod 2}
    (hv : C.IsMinLogical v) {P : Finset Q} (hP : P ⊆ supp v) (hne : P.Nonempty)
    (hproper : P ≠ supp v) :
    (∃ i, parityOn (H i) (indicator P) = 1) ∧
      ∀ i, parityOn (H i) (indicator P) = 1 → ∃ q ∈ H i, q ∉ P ∧ v q ≠ 0 := by
  constructor
  · by_contra hcon
    have hmem : indicator P ∈ C.K := by
      rw [hK]
      intro i
      rcases zmod2_cases (parityOn (H i) (indicator P)) with h | h
      · exact h
      · exact absurd ⟨i, h⟩ hcon
    rcases hv.eq_zero_or_eq_of_supp_subset hmem (by rw [supp_indicator]; exact hP) with h | h
    · have h1 : P = ∅ := by rw [← supp_indicator P, h, supp_zero]
      exact hne.ne_empty h1
    · apply hproper
      rw [← h, supp_indicator]
  · intro i hi
    have hr : IsCheck C.K (indicator (H i)) := by
      rw [hK]
      exact isCheck_indicator_kerOf H i
    have hodd : ∑ q ∈ P, indicator (H i) q = 1 := by
      have h1 : parityOn P (indicator (H i)) = 1 := by
        rw [parityOn_indicator_comm]
        exact hi
      exact h1
    obtain ⟨q, hqP, hrq, hvq⟩ := exists_new_qubit_of_odd_check hv.1.1 hr hP hodd
    refine ⟨q, ?_, hqP, hvq⟩
    by_contra hq
    apply hrq
    simp [indicator, hq]

end Generic

/-! ### G-R5: a model of the recursion of `generic.py` and its correctness

`visit` models `visit(root, support, syndrome, left)` (`generic.py:27–49`) and `search` the
root loop (`generic.py:51–56`):

* `H` — the syndrome rows (`checks`); `S` — the span of the stabilizer rows (the program
  reduces by an echelon basis); `D` — `max_degree`;
* a node is `(root, P, left)` with `P` the current support; its syndrome is recomputed from
  `P` (the program carries `syndrome ^ columns[q]` along);
* the children of a node — the qubits `q > root`, `q ∉ P` of the lowest violated check —
  and the roots are tried in an arbitrary fixed order (`Finset.toList`); the program uses
  the order of the input row, resp. increasing `q`.  The order does not affect whether a
  witness is returned.

This is a statement about the model, not about the Python text. -/

section Search

variable {Q ι : Type*} [Fintype Q] [LinearOrder Q] [Fintype ι] [LinearOrder ι]

open Classical in
/-- Model of `visit` (`generic.py:27–49`). -/
noncomputable def visit (H : ι → Finset Q) (S : Submodule (ZMod 2) (Q → ZMod 2)) (D : ℕ)
    (root : Q) : ℕ → Finset Q → Option (Finset Q)
  | 0, P =>
    if indicator P ∈ kerOf H then (if indicator P ∈ S then none else some P) else none
  | left + 1, P =>
    if indicator P ∈ kerOf H then (if indicator P ∈ S then none else some P)
    else if D * (left + 1) < wt (syndrome H (indicator P)) then none
    else if h : (supp (syndrome H (indicator P))).Nonempty then
      ((H ((supp (syndrome H (indicator P))).min' h)).filter
          fun q => root < q ∧ q ∉ P).toList.findSome?
        fun q => visit H S D root left (insert q P)
    else none

/-- Model of the root loop of `search` (`generic.py:51–56`). -/
noncomputable def search (H : ι → Finset Q) (S : Submodule (ZMod 2) (Q → ZMod 2)) (D : ℕ) :
    ℕ → Option (Finset Q)
  | 0 => none
  | cutoff + 1 => (univ : Finset Q).toList.findSome? fun q => visit H S D q cutoff {q}

theorem visit_sound (H : ι → Finset Q) (S : Submodule (ZMod 2) (Q → ZMod 2)) (D : ℕ)
    (root : Q) : ∀ (left : ℕ) (P L : Finset Q), visit H S D root left P = some L →
      indicator L ∈ kerOf H ∧ indicator L ∉ S ∧ L.card ≤ P.card + left := by
  intro left
  induction left with
  | zero =>
    intro P L h
    rw [visit] at h
    by_cases h1 : indicator P ∈ kerOf H
    · by_cases h2 : indicator P ∈ S
      · simp [h1, h2] at h
      · simp [h1, h2] at h
        subst h
        exact ⟨h1, h2, Nat.le_add_right _ _⟩
    · simp [h1] at h
  | succ left ih =>
    intro P L h
    rw [visit] at h
    by_cases h1 : indicator P ∈ kerOf H
    · by_cases h2 : indicator P ∈ S
      · simp [h1, h2] at h
      · simp [h1, h2] at h
        subst h
        exact ⟨h1, h2, Nat.le_add_right _ _⟩
    · by_cases h3 : D * (left + 1) < wt (syndrome H (indicator P))
      · simp [h1, h3] at h
      · by_cases h4 : (supp (syndrome H (indicator P))).Nonempty
        · simp only [h1, h3, h4, ↓reduceIte, ↓reduceDIte] at h
          obtain ⟨q, _, hq⟩ := List.exists_of_findSome?_eq_some h
          obtain ⟨a1, a2, a3⟩ := ih (insert q P) L hq
          have h5 := Finset.card_insert_le q P
          exact ⟨a1, a2, by omega⟩
        · simp [h1, h3, h4] at h

/-- **G-R5, soundness.**  A support returned by the search has zero syndrome, is outside
the stabilizer span and has at most `cutoff` qubits. -/
theorem search_sound (H : ι → Finset Q) (S : Submodule (ZMod 2) (Q → ZMod 2)) (D cutoff : ℕ)
    {L : Finset Q} (h : search H S D cutoff = some L) :
    indicator L ∈ kerOf H ∧ indicator L ∉ S ∧ L.card ≤ cutoff := by
  cases cutoff with
  | zero =>
    rw [search] at h
    exact absurd h (by simp)
  | succ c =>
    rw [search] at h
    obtain ⟨q, _, hq⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨a1, a2, a3⟩ := visit_sound H S D q c {q} L hq
    rw [Finset.card_singleton] at a3
    exact ⟨a1, a2, by omega⟩

/-- The induction of G-R5: along a minimum-weight logical `v` with least qubit `root`, every
node `P` with `root ∈ P ⊆ supp v` and enough budget returns a witness. -/
theorem visit_complete (H : ι → Finset Q) (C : Sector Q) (hK : C.K = kerOf H) (D : ℕ)
    (hD : ∀ q, degree H q ≤ D) {v : Q → ZMod 2} (hv : C.IsMinLogical v) {root : Q}
    (hroot : ∀ q', v q' ≠ 0 → root ≤ q') :
    ∀ (left : ℕ) (P : Finset Q), root ∈ P → P ⊆ supp v → wt v ≤ P.card + left →
      (visit H C.S D root left P).isSome := by
  have hvK : v ∈ kerOf H := by
    rw [← hK]
    exact hv.1.1
  have leaf : ∀ (left : ℕ) (P : Finset Q), P = supp v →
      (visit H C.S D root left P).isSome := by
    intro left P hP
    have hind : indicator P = v := eq_of_supp_eq (by rw [supp_indicator, hP])
    have h1 : indicator P ∈ kerOf H := by
      rw [hind]
      exact hvK
    have h2 : indicator P ∉ C.S := by
      rw [hind]
      exact hv.1.2
    cases left with
    | zero =>
      rw [visit]
      simp [h1, h2]
    | succ left =>
      rw [visit]
      simp [h1, h2]
  intro left
  induction left with
  | zero =>
    intro P _ hP hw
    apply leaf
    apply Finset.eq_of_subset_of_card_le hP
    unfold wt at hw
    omega
  | succ left ih =>
    intro P hrP hP hw
    by_cases hPv : P = supp v
    · exact leaf _ _ hPv
    · obtain ⟨⟨i0, hi0⟩, hstep⟩ := search_step H hK hv hP ⟨root, hrP⟩ hPv
      have h1 : indicator P ∉ kerOf H := by
        intro hmem
        have h6 := hmem i0
        rw [hi0] at h6
        exact one_ne_zero h6
      have hu : supp (indicator P) ⊆ supp v := by
        rw [supp_indicator]
        exact hP
      have hne : indicator P ≠ v := fun h => hPv (by rw [← h, supp_indicator])
      have hb := (syndrome_weight_bound H D hD hvK hu hne hw).2
      rw [wt_indicator, Nat.add_sub_cancel_left] at hb
      have h3 : ¬ D * (left + 1) < wt (syndrome H (indicator P)) := by omega
      have h4 : (supp (syndrome H (indicator P))).Nonempty := by
        refine ⟨i0, mem_supp.2 ?_⟩
        show parityOn (H i0) (indicator P) ≠ 0
        rw [hi0]
        exact one_ne_zero
      have hr := Finset.min'_mem (supp (syndrome H (indicator P))) h4
      have hr1 : parityOn (H ((supp (syndrome H (indicator P))).min' h4)) (indicator P) = 1 :=
        zmod2_ne_zero.1 ((mem_supp (v := syndrome H (indicator P))).1 hr)
      obtain ⟨q, hqH, hqP, hvq⟩ := hstep _ hr1
      have hlt : root < q := root_lt_of_not_mem hroot hrP hqP hvq
      have hrec := ih (insert q P) (Finset.mem_insert_of_mem hrP)
        (by
          intro x hx
          rcases Finset.mem_insert.1 hx with h | h
          · rw [h]
            exact mem_supp.2 hvq
          · exact hP h)
        (by
          rw [Finset.card_insert_of_notMem hqP]
          omega)
      rw [visit]
      simp only [h1, h3, h4, ↓reduceIte, ↓reduceDIte]
      rw [List.findSome?_isSome_iff]
      exact ⟨q, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hqH, hlt, hqP⟩), hrec⟩

/-- **G-R5, completeness.**  If `D` bounds the column weights (`max_degree`), the
stabilizers have zero syndrome and a logical of weight at most `cutoff` exists, the search
returns a support — by `search_sound` a logical of weight at most `cutoff`.  So `EXCLUDED`
from the search means there is none. -/
theorem search_complete (H : ι → Finset Q) (S : Submodule (ZMod 2) (Q → ZMod 2))
    (hSK : S ≤ kerOf H) (D : ℕ) (hD : ∀ q, degree H q ≤ D) (cutoff : ℕ)
    (h : ∃ v : Q → ZMod 2, v ∈ kerOf H ∧ v ∉ S ∧ wt v ≤ cutoff) :
    (search H S D cutoff).isSome := by
  obtain ⟨w, hwK, hwS, hwc⟩ := h
  let C : Sector Q := ⟨kerOf H, S, hSK⟩
  have hwl : C.IsLogical w := ⟨hwK, hwS⟩
  obtain ⟨v, hv⟩ := Sector.exists_isCostMin (C := C) wt ⟨w, hwl⟩
  have hmin : C.IsMinLogical v := hv
  have hvc : wt v ≤ cutoff := le_trans (hv.2 w hwl) hwc
  have hv0 : v ≠ 0 := hv.1.ne_zero
  obtain ⟨root, hr, hroot⟩ := exists_least_qubit hv0
  have hw1 : wt v ≠ 0 := fun h0 => hv0 (eq_zero_of_wt_eq_zero h0)
  cases cutoff with
  | zero => omega
  | succ c =>
    rw [search, List.findSome?_isSome_iff]
    refine ⟨root, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
    apply visit_complete H C rfl D hD hmin hroot c {root} (Finset.mem_singleton_self _)
    · intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact mem_supp.2 hr
    · rw [Finset.card_singleton]
      omega

end Search

end QEDVerify.Code03

/-! ## Axiom audit -/

open QEDVerify QEDVerify.Code03 in
#print axioms kerOf_chkRow
open QEDVerify QEDVerify.Code03 in
#print axioms rowSpace_bndRow
#print axioms QEDVerify.Code03.min_le_wt_of_logical
#print axioms QEDVerify.Code03.colVec_isLogical
#print axioms QEDVerify.Code03.rowVec_isLogical
#print axioms QEDVerify.Code03.min_le_wt_of_cycle'
#print axioms QEDVerify.Code03.circ_transpose
#print axioms QEDVerify.Code03.rev_vecMul_circ
#print axioms QEDVerify.Code03.leftKer_bound_of_ker_bound
#print axioms QEDVerify.Code03.isCheck_ones
#print axioms QEDVerify.Code03.IsProductModel.min_le_wt
#print axioms QEDVerify.Code03.IsProductModel.min_le_wt_neg
#print axioms QEDVerify.Code03.IsProductModel.exists_logical_col
#print axioms QEDVerify.Code03.IsProductModel.exists_logical_row
#print axioms QEDVerify.Code03.IsProductModel.even_wt
#print axioms QEDVerify.Code03.IsProductModel.cutoff_parity
#print axioms QEDVerify.Code03.IsProductModel.comm
#print axioms QEDVerify.Code03.exists_missing_generator
#print axioms QEDVerify.Code03.min_le_wt_of_ne_zero
#print axioms QEDVerify.Code03.model_X
#print axioms QEDVerify.Code03.model_dZ
#print axioms QEDVerify.Code03.model_dX
#print axioms QEDVerify.Code03.bound_of_relabelled
#print axioms QEDVerify.Code03.tauN_val
#print axioms QEDVerify.Code03.numbered_model_Z
#print axioms QEDVerify.Code03.numbered_model_X
#print axioms QEDVerify.Code03.lower_bound_both_sectors
#print axioms QEDVerify.Code03.upper_bound_both_sectors
#print axioms QEDVerify.Code03.code3_distance
#print axioms QEDVerify.Code03.code5_distance
#print axioms QEDVerify.Code03.exists_least_qubit
#print axioms QEDVerify.Code03.syndrome_weight_bound
#print axioms QEDVerify.Code03.search_step
#print axioms QEDVerify.Code03.search_sound
#print axioms QEDVerify.Code03.search_complete
