/-
New pruning rules of the code24 search (`memory/entries/0029_code24/tools/fast.cpp`,
`prepare.py`, `proof.md`; rule catalogue `verification/rules/BY_CODE.md`, rule IDs
`C24-R1 … C24-R21`).

Everything in this file is proved (no `sorry`, no axioms beyond Lean's three standard ones; see
the `#print axioms` block at the end).  Rules that are theorems of the shared library or of
`QEDVerify.Code06` are not repeated. See `verification/rules/RULES.md` for the corresponding
theorems.

Setting as in `QEDVerify.Code06`: `rows : ι → Finset Q` are the syndrome rows of the sector
that is searched, a polygon inside `L` is a cycle of `Code06.tanner rows L`, and
`Code06.HasPolygon rows L k` says that one with at most `k` qubits exists.

Contents.
* C24-R9   the trace argument: `not_cubic_girth7_card22`,
           `exists_cycle_le_six_of_cubic_card_22`, `exists_cycle_le_six_of_card_le_22`,
           `hasPolygon_six_of_card_le_22`;
* C24-R12  `not_hasPolygon_three_of_no_hexPattern`, `hasPolygon_three_of_hexPattern`;
* C24-R16  `clash_bound`;
* C24-R18  `row_capacity`, `card_inter_row_le_row_limit`, `row_limit_22`, `not_mem_of_row_full`;
* C24-R21  `Packed.tight`, `exists_new_qubit_in_charged`;
* C24-R1   `affine_commute` (the algebraic part of H4);
* C24-R4   `isAut_pow`, `permutesRows_pow`;
* C24-R5   `not_mem_of_generator_half`;
* C24-R13  `orbMin`, `orbMin_pow`, `exists_pow_anchor`, `roots_complete_orbit_min`,
           `isPolygon_reverse`, `exists_oriented`;
* the root of the search at cutoff 22: `exists_minLogical_rooted_22`.
-/
import QEDVerify
import QEDVerify.Code06

set_option linter.unusedSectionVars false

namespace QEDVerify.Code24

open Finset

/-! ### C24-R9: the trace argument -/

section Trace

variable {V : Type*} {G : SimpleGraph V}

/-- If every cycle has length at least `g`, two paths with the same ends whose lengths add up
to less than `g` are equal. -/
theorem path_unique {g : ℕ} (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length < g) : p = q := by
  by_contra hne
  obtain ⟨x, c, hc, hl⟩ := Moore.exists_isCycle_of_two_paths hp hq hne
  have := hg x c hc
  omega

theorem isPath2 {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) :
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
  rw [SimpleGraph.Walk.cons_isPath_iff]
  refine ⟨Moore.isPath_edge h2, ?_⟩
  simp [h1.ne, hac]

theorem isPath3 {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
      (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil))).IsPath := by
  rw [SimpleGraph.Walk.cons_isPath_iff]
  refine ⟨isPath2 h2 h3 hbd, ?_⟩
  simp [h1.ne, hac, had]

theorem isPath4 {a b c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e)
    (hce : c ≠ e) :
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
      (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 SimpleGraph.Walk.nil)))).IsPath := by
  rw [SimpleGraph.Walk.cons_isPath_iff]
  refine ⟨isPath3 h2 h3 h4 hbd hbe hce, ?_⟩
  simp [h1.ne, hac, had, hae]

variable (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 7 ≤ c.length)
include hg

/-- Girth `≥ 7`: no triangle. -/
theorem no_triangle {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj a c) : False := by
  have h := path_unique hg (isPath2 h1 h2 h3.ne) (Moore.isPath_edge h3)
    (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega)
  have h' := congrArg SimpleGraph.Walk.length h
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h'
  omega

/-- Girth `≥ 7`: two distinct vertices have at most one common neighbour. -/
theorem common_nbr_unique {a b b' c : V} (hac : a ≠ c) (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h1' : G.Adj a b') (h2' : G.Adj b' c) : b = b' := by
  have h := path_unique hg (isPath2 h1 h2 hac) (isPath2 h1' h2' hac)
    (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega)
  have h' := congrArg SimpleGraph.Walk.support h
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at h'
  simp at h'
  exact h'

/-- Girth `≥ 7`: between two distinct non-adjacent vertices there is at most one walk of
length 3 (it is a path). -/
theorem three_path_unique {u w x w' x' v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (h1 : G.Adj u w) (h2 : G.Adj w x) (h3 : G.Adj x v)
    (h1' : G.Adj u w') (h2' : G.Adj w' x') (h3' : G.Adj x' v) : w = w' := by
  have hux : u ≠ x := fun h => hnuv (by rw [h]; exact h3)
  have hux' : u ≠ x' := fun h => hnuv (by rw [h]; exact h3')
  have hwv : w ≠ v := fun h => hnuv (by rw [← h]; exact h1)
  have hwv' : w' ≠ v := fun h => hnuv (by rw [← h]; exact h1')
  have h := path_unique hg (isPath3 h1 h2 h3 hux huv hwv) (isPath3 h1' h2' h3' hux' huv hwv')
    (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega)
  have h' := congrArg SimpleGraph.Walk.support h
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at h'
  simp at h'
  exact h'.1

/-- Girth `≥ 7`: two distinct non-adjacent vertices are not joined by a walk of length 3 and
a walk of length 2 at the same time. -/
theorem no_two_three {u w x y v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (h1 : G.Adj u w) (h2 : G.Adj w x) (h3 : G.Adj x v) (k1 : G.Adj u y) (k2 : G.Adj y v) :
    False := by
  have hux : u ≠ x := fun h => hnuv (by rw [h]; exact h3)
  have hwv : w ≠ v := fun h => hnuv (by rw [← h]; exact h1)
  have h := path_unique hg (isPath3 h1 h2 h3 hux huv hwv) (isPath2 k1 k2 huv)
    (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega)
  have h' := congrArg SimpleGraph.Walk.length h
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h'
  omega

omit hg

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The `(u, v)` entry of `A²` is the number of common neighbours. -/
theorem sq_apply (u v : V) :
    (G.adjMatrix ℕ * G.adjMatrix ℕ) u v
      = ((G.neighborFinset u).filter fun w => G.Adj w v).card := by
  rw [SimpleGraph.adjMatrix_mul_apply, Finset.card_filter]
  rfl

theorem exists_of_sq_apply_ne_zero {u v : V}
    (h : (G.adjMatrix ℕ * G.adjMatrix ℕ) u v ≠ 0) : ∃ w, G.Adj u w ∧ G.Adj w v := by
  rw [sq_apply] at h
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter] at hw
  exact ⟨w, (G.mem_neighborFinset u w).1 hw.1, hw.2⟩

include hg

theorem sq_apply_adj {u v : V} (h : G.Adj u v) :
    (G.adjMatrix ℕ * G.adjMatrix ℕ) u v = 0 := by
  rw [sq_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hwv
  exact no_triangle hg ((G.mem_neighborFinset u w).1 hw) hwv h

theorem sq_apply_le_one {u v : V} (h : u ≠ v) :
    (G.adjMatrix ℕ * G.adjMatrix ℕ) u v ≤ 1 := by
  rw [sq_apply, Finset.card_le_one]
  intro w hw w' hw'
  rw [Finset.mem_filter] at hw hw'
  exact common_nbr_unique hg h ((G.mem_neighborFinset u w).1 hw.1) hw.2
    ((G.mem_neighborFinset u w').1 hw'.1) hw'.2

theorem cube_apply_self (u : V) :
    (G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u u = 0 := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  apply Finset.sum_eq_zero
  intro w hw
  exact sq_apply_adj hg ((G.mem_neighborFinset u w).1 hw).symm

theorem cube_apply_adj_le (hdeg : ∀ v, G.degree v = 3) {u v : V} (h : G.Adj u v) :
    (G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u v ≤ 5 := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 h
  rw [← Finset.add_sum_erase _ _ hv]
  have h1 : (G.adjMatrix ℕ * G.adjMatrix ℕ) v v = 3 := by
    rw [SimpleGraph.adjMatrix_mul_self_apply_self, Nat.cast_id]
    exact hdeg v
  have h2 : ∑ w ∈ (G.neighborFinset u).erase v, (G.adjMatrix ℕ * G.adjMatrix ℕ) w v ≤ 2 := by
    have h3 : ((G.neighborFinset u).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree, hdeg u]
    calc ∑ w ∈ (G.neighborFinset u).erase v, (G.adjMatrix ℕ * G.adjMatrix ℕ) w v
        ≤ ∑ _w ∈ (G.neighborFinset u).erase v, 1 :=
          Finset.sum_le_sum fun w hw => sq_apply_le_one hg (Finset.ne_of_mem_erase hw)
      _ = 2 := by rw [Finset.sum_const, h3]; rfl
  omega

theorem cube_add_sq_le_one {u v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v) :
    (G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u v
      + (G.adjMatrix ℕ * G.adjMatrix ℕ) u v ≤ 1 := by
  rw [SimpleGraph.adjMatrix_mul_apply]
  by_cases hex : ∃ w ∈ G.neighborFinset u, (G.adjMatrix ℕ * G.adjMatrix ℕ) w v ≠ 0
  · obtain ⟨w, hw, hwne⟩ := hex
    have huw := (G.mem_neighborFinset u w).1 hw
    obtain ⟨x, hwx, hxv⟩ := exists_of_sq_apply_ne_zero hwne
    have hwv : w ≠ v := fun h => hnuv (by rw [← h]; exact huw)
    have h1 : ∑ w' ∈ G.neighborFinset u, (G.adjMatrix ℕ * G.adjMatrix ℕ) w' v
        = (G.adjMatrix ℕ * G.adjMatrix ℕ) w v := by
      apply Finset.sum_eq_single_of_mem w hw
      intro w' hw' hne
      by_contra hne0
      obtain ⟨x', hwx', hxv'⟩ := exists_of_sq_apply_ne_zero hne0
      exact hne (three_path_unique hg huv hnuv huw hwx hxv
        ((G.mem_neighborFinset u w').1 hw') hwx' hxv').symm
    have h2 : (G.adjMatrix ℕ * G.adjMatrix ℕ) u v = 0 := by
      by_contra hne0
      obtain ⟨y, huy, hyv⟩ := exists_of_sq_apply_ne_zero hne0
      exact no_two_three hg huv hnuv huw hwx hxv huy hyv
    rw [h1, h2]
    have := sq_apply_le_one hg hwv
    omega
  · push Not at hex
    have h1 : ∑ w' ∈ G.neighborFinset u, (G.adjMatrix ℕ * G.adjMatrix ℕ) w' v = 0 :=
      Finset.sum_eq_zero hex
    rw [h1]
    have := sq_apply_le_one hg huv
    omega

omit hg

/-- Row sums of `A * X` in a cubic graph. -/
theorem rowsum_mul (hdeg : ∀ v, G.degree v = 3) (X : Matrix V V ℕ) (r : ℕ)
    (hX : ∀ w, ∑ v, X w v = r) (u : V) : ∑ v, (G.adjMatrix ℕ * X) u v = 3 * r := by
  simp only [SimpleGraph.adjMatrix_mul_apply]
  rw [Finset.sum_comm]
  simp only [hX]
  rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hdeg, smul_eq_mul]

theorem rowsum_one (w : V) : ∑ v, (1 : Matrix V V ℕ) w v = 1 := by
  simp [Matrix.one_apply]

/-- **The Moore identity, entrywise over `ℕ`.**  In a cubic graph on 22 vertices without
cycles of length `≤ 6`:  `A³ + A² = J + 4 A + 2 I`. -/
theorem moore_identity_nat (hdeg : ∀ v, G.degree v = 3) (hcard : Fintype.card V = 22)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 7 ≤ c.length) (u v : V) :
    (G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u v
        + (G.adjMatrix ℕ * G.adjMatrix ℕ) u v
      = 1 + 4 * G.adjMatrix ℕ u v + 2 * (if u = v then 1 else 0) := by
  have r1 : ∀ w, ∑ v, G.adjMatrix ℕ w v = 3 := by
    intro w
    have h := rowsum_mul hdeg (1 : Matrix V V ℕ) 1 rowsum_one w
    rw [Matrix.mul_one] at h
    rw [h]
  have r2 : ∀ w, ∑ v, (G.adjMatrix ℕ * G.adjMatrix ℕ) w v = 9 := fun w =>
    rowsum_mul hdeg _ 3 r1 w
  have r3 : ∀ w, ∑ v, (G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) w v = 27 := fun w =>
    rowsum_mul hdeg _ 9 r2 w
  have hle : ∀ v ∈ (Finset.univ : Finset V),
      (G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u v
          + (G.adjMatrix ℕ * G.adjMatrix ℕ) u v
        ≤ 1 + 4 * G.adjMatrix ℕ u v + 2 * (if u = v then 1 else 0) := by
    intro v _
    by_cases huv : u = v
    · subst huv
      have h1 := cube_apply_self hg u
      have h2 : (G.adjMatrix ℕ * G.adjMatrix ℕ) u u = 3 := by
        rw [SimpleGraph.adjMatrix_mul_self_apply_self, Nat.cast_id]
        exact hdeg u
      rw [h1, h2]
      simp only [↓reduceIte]
      omega
    · by_cases hadj : G.Adj u v
      · have h1 := cube_apply_adj_le hg hdeg hadj
        have h2 := sq_apply_adj hg hadj
        have h3 : G.adjMatrix ℕ u v = 1 := by
          simp only [SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte]
        rw [h2, h3]
        omega
      · have h1 := cube_add_sq_le_one hg huv hadj
        omega
  have hsum : ∑ v, ((G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u v
        + (G.adjMatrix ℕ * G.adjMatrix ℕ) u v)
      = ∑ v, (1 + 4 * G.adjMatrix ℕ u v + 2 * (if u = v then 1 else 0)) := by
    rw [Finset.sum_add_distrib, r3 u, r2 u, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, r1 u, Finset.sum_ite_eq, Finset.sum_const,
      Finset.card_univ, hcard]
    simp
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsum v (Finset.mem_univ v)

theorem cast_adj (u v : V) :
    ((G.adjMatrix ℕ u v : ℕ) : ZMod 7) = G.adjMatrix (ZMod 7) u v := by
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

theorem cast_sq (u v : V) :
    (((G.adjMatrix ℕ * G.adjMatrix ℕ) u v : ℕ) : ZMod 7)
      = (G.adjMatrix (ZMod 7) * G.adjMatrix (ZMod 7)) u v := by
  rw [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_mul_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun w _ => cast_adj w v

theorem cast_cube (u v : V) :
    (((G.adjMatrix ℕ * (G.adjMatrix ℕ * G.adjMatrix ℕ)) u v : ℕ) : ZMod 7)
      = (G.adjMatrix (ZMod 7) * (G.adjMatrix (ZMod 7) * G.adjMatrix (ZMod 7))) u v := by
  rw [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_mul_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun w _ => cast_sq w v

/-- The trace recursion: from `A³ + A² = J + 4 A + 2` and `A J = 3 J`. -/
theorem trace_step {A J : Matrix V V (ZMod 7)}
    (hA : A ^ 3 + A ^ 2 = J + (4 : ZMod 7) • A + (2 : ZMod 7) • (1 : Matrix V V (ZMod 7)))
    (hAJ : A * J = (3 : ZMod 7) • J) (k : ℕ) :
    Matrix.trace (A ^ (k + 3)) + Matrix.trace (A ^ (k + 2))
      = 3 ^ k * Matrix.trace J + 4 * Matrix.trace (A ^ (k + 1)) + 2 * Matrix.trace (A ^ k) := by
  have hJk : ∀ k : ℕ, A ^ k * J = (3 : ZMod 7) ^ k • J := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ A n, mul_assoc, hAJ, Matrix.mul_smul, ih, smul_smul, pow_succ (3 : ZMod 7) n,
        mul_comm]
  have e3 : A ^ (k + 3) = A ^ k * A ^ 3 := pow_add A k 3
  have e2 : A ^ (k + 2) = A ^ k * A ^ 2 := pow_add A k 2
  have e1 : A ^ (k + 1) = A ^ k * A := pow_succ A k
  have h : A ^ k * A ^ 3 + A ^ k * A ^ 2
      = (3 : ZMod 7) ^ k • J + (4 : ZMod 7) • (A ^ k * A) + (2 : ZMod 7) • A ^ k := by
    rw [← mul_add, hA, mul_add, mul_add, hJk, Matrix.mul_smul, Matrix.mul_smul, mul_one]
  rw [e3, e2, e1, ← Matrix.trace_add, h, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- **C24-R9 (trace argument), core.**  There is no simple graph on 22 vertices in which every
vertex has degree 3 and every cycle has length at least 7.

Proof (the reviewer's second proof, no eigenvalues).  Counting walks of length `≤ 3` between
two vertices in the three cases "equal / adjacent / neither" gives entrywise
`A³ + A² ≤ J + 4A + 2I`; both sides have row sums 36, so equality holds
(`moore_identity_nat`).  Over `ZMod 7`, with `A J = 3 J`, `tr I = tr J = 22`, `tr A = 0`,
`tr A² = 66`, the identity gives `tr A⁷ = 528` (`trace_step`), while
`tr A⁷ = (tr A)⁷ = 0` for a matrix over `ZMod 7` (`ZMod.trace_pow_card`); `528 ≠ 0` mod 7. -/
theorem not_cubic_girth7_card22 (hdeg : ∀ v, G.degree v = 3) (hcard : Fintype.card V = 22)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 7 ≤ c.length) : False := by
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix V V (ZMod 7), A = G.adjMatrix (ZMod 7) := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : Matrix V V (ZMod 7), J = Matrix.of fun _ _ => (1 : ZMod 7) :=
    ⟨_, rfl⟩
  have hentry : ∀ u v, (A * (A * A)) u v + (A * A) u v
      = 1 + 4 * A u v + 2 * (if u = v then 1 else 0) := by
    intro u v
    have h := congrArg (Nat.cast : ℕ → ZMod 7) (moore_identity_nat hdeg hcard hg u v)
    rw [Nat.cast_add, cast_cube, cast_sq, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_mul, cast_adj] at h
    rw [hAdef, h]
    split_ifs <;> simp
  have hA : A ^ 3 + A ^ 2 = J + (4 : ZMod 7) • A + (2 : ZMod 7) • (1 : Matrix V V (ZMod 7)) := by
    have e3 : A ^ 3 = A * (A * A) := by rw [pow_succ', pow_two]
    have e2 : A ^ 2 = A * A := pow_two A
    rw [e3, e2]
    ext u v
    rw [Matrix.add_apply, hentry u v, hJdef]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
      smul_eq_mul]
  have hAJ : A * J = (3 : ZMod 7) • J := by
    ext u v
    rw [hAdef, SimpleGraph.adjMatrix_mul_apply, hJdef]
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
      G.card_neighborFinset_eq_degree, hdeg u]
    simp
  have hJ : Matrix.trace J = 22 := by
    rw [hJdef]
    simp [Matrix.trace, hcard]
  have h0 : Matrix.trace (A ^ 0) = 22 := by
    rw [pow_zero, Matrix.trace_one, hcard]
    simp
  have h1 : Matrix.trace (A ^ 1) = 0 := by
    rw [pow_one, hAdef]
    simp
  have h2 : Matrix.trace (A ^ 2) = 66 := by
    rw [pow_two, hAdef]
    simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, hdeg]
    simp [hcard]
    norm_num
  have s0 : Matrix.trace (A ^ 3) + Matrix.trace (A ^ 2)
      = 3 ^ 0 * Matrix.trace J + 4 * Matrix.trace (A ^ 1) + 2 * Matrix.trace (A ^ 0) :=
    trace_step hA hAJ 0
  have s1 : Matrix.trace (A ^ 4) + Matrix.trace (A ^ 3)
      = 3 ^ 1 * Matrix.trace J + 4 * Matrix.trace (A ^ 2) + 2 * Matrix.trace (A ^ 1) :=
    trace_step hA hAJ 1
  have s2 : Matrix.trace (A ^ 5) + Matrix.trace (A ^ 4)
      = 3 ^ 2 * Matrix.trace J + 4 * Matrix.trace (A ^ 3) + 2 * Matrix.trace (A ^ 2) :=
    trace_step hA hAJ 2
  have s3 : Matrix.trace (A ^ 6) + Matrix.trace (A ^ 5)
      = 3 ^ 3 * Matrix.trace J + 4 * Matrix.trace (A ^ 4) + 2 * Matrix.trace (A ^ 3) :=
    trace_step hA hAJ 3
  have s4 : Matrix.trace (A ^ 7) + Matrix.trace (A ^ 6)
      = 3 ^ 4 * Matrix.trace J + 4 * Matrix.trace (A ^ 5) + 2 * Matrix.trace (A ^ 4) :=
    trace_step hA hAJ 4
  have h7 : Matrix.trace (A ^ 7) = 528 := by
    linear_combination s4 - s3 + 5 * s2 - 7 * s1 + 25 * s0 - 43 * h2 + 86 * h1 + 50 * h0
      + 103 * hJ
  have hfrob : Matrix.trace (A ^ 7) = Matrix.trace A ^ 7 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact ZMod.trace_pow_card A
  rw [pow_one] at h1
  rw [h7, h1] at hfrob
  exact absurd hfrob (by decide)

/-- **C24-R9 (trace argument), the reviewer's target T24-1.**  A simple graph on 22 vertices in
which every vertex has degree 3 contains a cycle of length at most 6. -/
theorem exists_cycle_le_six_of_cubic_card_22 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) (hcard : Fintype.card V = 22) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ 6 := by
  classical
  by_contra hcon
  push Not at hcon
  exact not_cubic_girth7_card22 hdeg hcard fun x c hc => hcon x c hc

/-- **C24-R9 with C24-R8, in the form the program needs** (`fast.cpp:282-287`,
`if(W==22)gmax=min(6,gmax)`).  A simple graph on a nonempty set of at most 22 vertices in which
every vertex has degree at least 3 contains a cycle of length at most 6.  Below 22 vertices
this is the Moore bound (`Moore.moore_cubic_odd`, `M(7) = 22`); at exactly 22 vertices the
Moore count around any vertex forces degree exactly 3, and the trace argument applies. -/
theorem exists_cycle_le_six_of_card_le_22 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 3 ≤ G.degree v)
    (hcard : Fintype.card V ≤ 22) : ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ 6 := by
  classical
  by_contra hcon
  push Not at hcon
  have hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 7 ≤ c.length := fun x c hc => hcon x c hc
  have h22 : 22 ≤ Fintype.card V := by
    have h := Moore.moore_cubic_odd (h := 3) hdeg hg
    norm_num at h
    exact h
  have hdeg' : ∀ v, G.degree v = 3 := by
    intro v
    have h1 := Moore.card_tree_ge (d := 2) hdeg hg v (G.neighborFinset v)
      (fun x hx => (G.mem_neighborFinset v x).1 hx) 3 (by omega)
    have h2 : (Moore.tree G v (G.neighborFinset v) 3).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [G.card_neighborFinset_eq_degree, Moore.sum_two_pow] at h1
    have h3 := hdeg v
    norm_num at h1
    omega
  exact not_cubic_girth7_card22 hdeg' (le_antisymm hcard h22) hg

end Trace

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {ι : Type*}

/-- **C24-R7–R10 at the decisive weight** (`proof.md` "Maximum necessary seed length").  Let
every qubit of the nonempty zero-syndrome set `L` lie on at least 3 rows (H2) and let distinct
rows share at most one qubit (H3).  If `|L| ≤ 22`, there is a polygon inside `L` with at most
6 qubits: `k(L) ≤ 6`.  (The shared `Code06.hasPolygon_table` gives this only for `|L| ≤ 21`.) -/
theorem hasPolygon_six_of_card_le_22 [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hsq : Code06.SquareFree rows) (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card ≤ 22) : Code06.HasPolygon rows L 6 := by
  classical
  obtain ⟨π, hπ⟩ := Code06.exists_isPairing rows L hL
  have : Nonempty {q // q ∈ L} := let ⟨q, hq⟩ := hne; ⟨⟨q, hq⟩⟩
  have hdeg' : ∀ x, 3 ≤ (Code06.pairGraph rows L π hπ).degree x := by
    intro x
    rw [Code06.pairGraph_degree hsq hπ x]
    exact hdeg x.1 x.2
  have hcard' : Fintype.card {q // q ∈ L} ≤ 22 := by
    rw [Fintype.card_coe]
    exact hcard
  obtain ⟨x, c, hc, hl⟩ := exists_cycle_le_six_of_card_le_22 _ hdeg' hcard'
  obtain ⟨y, c', hc', hl'⟩ := Code06.exists_tanner_cycle_of_pairGraph_cycle hπ hc
  exact ⟨y, c', hc', by omega⟩


open Code06

/-! ### C24-R12: no root of size 3 -/

/-- The pattern searched by `fast.cpp:215-218`: a row `r`, a qubit `q ∈ r`, another row
`t ∋ q`, a qubit `v ∈ t` other than `q`, a third row `u ∋ v` (`u ≠ r`, `u ≠ t`) that meets `r`
(`intersect[r][u] != 65535`). -/
def HexPattern (rows : ι → Finset Q) : Prop :=
  ∃ (r t u : ι) (q v x : Q), q ∈ rows r ∧ q ∈ rows t ∧ t ≠ r ∧ v ∈ rows t ∧ v ≠ q ∧
    v ∈ rows u ∧ u ≠ r ∧ u ≠ t ∧ x ∈ rows r ∧ x ∈ rows u

theorem hexPattern_core {rows : ι → Finset Q} {L : Finset Q} {y0 y1 y2 y3 y4 y5 : Q ⊕ ι}
    {r : ι} (h0 : y0 = Sum.inr r) (a01 : (tanner rows L).Adj y0 y1)
    (a12 : (tanner rows L).Adj y1 y2) (a23 : (tanner rows L).Adj y2 y3)
    (a34 : (tanner rows L).Adj y3 y4) (a45 : (tanner rows L).Adj y4 y5)
    (a50 : (tanner rows L).Adj y5 y0) (n20 : y2 ≠ y0) (n40 : y4 ≠ y0) (n42 : y4 ≠ y2)
    (n31 : y3 ≠ y1) : HexPattern rows := by
  subst h0
  rcases y1 with q | i1
  · rcases y2 with q2 | t
    · exact absurd a12 tanner_adj_inl_inl
    · rcases y3 with v | i3
      · rcases y4 with q4 | u
        · exact absurd a34 tanner_adj_inl_inl
        · rcases y5 with x | i5
          · exact ⟨r, t, u, q, v, x, a01.2, a12.2, fun h => n20 (by rw [h]), a23.2,
              fun h => n31 (by rw [h]), a34.2, fun h => n40 (by rw [h]),
              fun h => n42 (by rw [h]), a50.2, a45.2⟩
          · exact absurd a45 tanner_adj_inr_inr
      · exact absurd a23 tanner_adj_inr_inr
  · exact absurd a01 tanner_adj_inr_inr

/-- **C24-R12 (the hexagon test finds every hexagon).**  Under H3, a polygon with at most 3
qubits inside any set `L` exhibits the pattern of `fast.cpp:215-218`. -/
theorem hexPattern_of_hasPolygon_three {rows : ι → Finset Q} {L : Finset Q}
    (hsq : SquareFree rows) (h : HasPolygon rows L 3) : HexPattern rows := by
  obtain ⟨x, c, hc, hl⟩ := h
  have h6 := six_le_length_of_isCycle hsq hc
  have hlen : c.length = 6 := by omega
  have hne : ∀ i j, 1 ≤ i → i ≤ 6 → 1 ≤ j → j ≤ 6 → i ≠ j → c.getVert i ≠ c.getVert j := by
    intro i j hi1 hi6 hj1 hj6 hij h
    exact hij (hc.getVert_injOn (show i ∈ {i | 1 ≤ i ∧ i ≤ c.length} from ⟨hi1, by omega⟩)
      (show j ∈ {i | 1 ≤ i ∧ i ≤ c.length} from ⟨hj1, by omega⟩) h)
  have e6 : c.getVert 6 = c.getVert 0 := by
    rw [← hlen, c.getVert_length, c.getVert_zero]
  have a01 : (tanner rows L).Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have a12 : (tanner rows L).Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have a23 : (tanner rows L).Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
  have a34 : (tanner rows L).Adj (c.getVert 3) (c.getVert 4) := c.adj_getVert_succ (by omega)
  have a45 : (tanner rows L).Adj (c.getVert 4) (c.getVert 5) := c.adj_getVert_succ (by omega)
  have a56 : (tanner rows L).Adj (c.getVert 5) (c.getVert 6) := c.adj_getVert_succ (by omega)
  have a61 : (tanner rows L).Adj (c.getVert 6) (c.getVert 1) := by rw [e6]; exact a01
  rcases h0 : c.getVert 0 with q0 | r
  · rcases h1 : c.getVert 1 with q1 | r
    · rw [h0, h1] at a01
      exact absurd a01 tanner_adj_inl_inl
    · exact hexPattern_core h1 a12 a23 a34 a45 a56 a61
        (hne 3 1 (by omega) (by omega) (by omega) (by omega) (by omega))
        (hne 5 1 (by omega) (by omega) (by omega) (by omega) (by omega))
        (hne 5 3 (by omega) (by omega) (by omega) (by omega) (by omega))
        (hne 4 2 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact hexPattern_core (e6.trans h0) a61 a12 a23 a34 a45 a56
      (hne 2 6 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hne 4 6 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hne 4 2 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hne 3 1 (by omega) (by omega) (by omega) (by omega) (by omega))

/-- **C24-R12 (H9 from the test).**  Under H3, if the test of `fast.cpp:215-218` finds nothing,
no set of qubits contains a polygon with at most 3 qubits: every polygon has size `≥ 4`, and
roots of size 3 need not be enumerated (`gmin = 4`). -/
theorem not_hasPolygon_three_of_no_hexPattern {rows : ι → Finset Q} (hsq : SquareFree rows)
    (h : ¬ HexPattern rows) (L : Finset Q) : ¬ HasPolygon rows L 3 :=
  fun hp => h (hexPattern_of_hasPolygon_three hsq hp)

/-- **C24-R12 (converse: the test reports only hexagons).**  Under H3 the pattern of
`fast.cpp:215-218` is a Tanner hexagon; the qubit common to `r` and `u` differs from `q` and
from `v`. -/
theorem hasPolygon_three_of_hexPattern {rows : ι → Finset Q} (hsq : SquareFree rows)
    (h : HexPattern rows) : HasPolygon rows univ 3 := by
  obtain ⟨r, t, u, q, v, x, hqr, hqt, htr, hvt, hvq, hvu, hur, hut, hxr, hxu⟩ := h
  have hxq : q ≠ x := by
    rintro rfl
    exact hvq (hsq t u (Ne.symm hut) q v hqt hxu hvt hvu).symm
  have hxv : v ≠ x := by
    rintro rfl
    exact hvq (hsq r t (Ne.symm htr) q v hqr hqt hxr hvt).symm
  have b1 : (tanner rows univ).Adj (Sum.inl q) (Sum.inr r) := ⟨Finset.mem_univ _, hqr⟩
  have b2 : (tanner rows univ).Adj (Sum.inr r) (Sum.inl x) := ⟨Finset.mem_univ _, hxr⟩
  have d1 : (tanner rows univ).Adj (Sum.inl q) (Sum.inr t) := ⟨Finset.mem_univ _, hqt⟩
  have d2 : (tanner rows univ).Adj (Sum.inr t) (Sum.inl v) := ⟨Finset.mem_univ _, hvt⟩
  have d3 : (tanner rows univ).Adj (Sum.inl v) (Sum.inr u) := ⟨Finset.mem_univ _, hvu⟩
  have d4 : (tanner rows univ).Adj (Sum.inr u) (Sum.inl x) := ⟨Finset.mem_univ _, hxu⟩
  have p1 := isPath2 b1 b2 (fun h => hxq (Sum.inl.inj h))
  have p2 := isPath4 d1 d2 d3 d4 (fun h => hvq (Sum.inl.inj h).symm) (by simp)
    (fun h => hxq (Sum.inl.inj h)) (fun h => hut (Sum.inr.inj h).symm) (by simp)
    (fun h => hxv (Sum.inl.inj h))
  obtain ⟨y, c, hc, hl⟩ := Moore.exists_isCycle_of_two_paths p1 p2 (by
    intro h
    have h' := congrArg SimpleGraph.Walk.length h
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h'
    omega)
  refine ⟨y, c, hc, ?_⟩
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hl
  omega

/-! ### C24-R16: the clash bound `m - e` -/

open Classical in
/-- The pairs counted by `fast.cpp:139-142`: unordered pairs (`c < c'`) of rows of `O` that
have a common qubit in `A` (`intersect[c][c'] != 65535 && !ban[q]`; under H3 the common qubit
is unique). -/
noncomputable def clashPairs [LinearOrder ι] (rows : ι → Finset Q) (A : Finset Q)
    (O : Finset ι) : Finset (ι × ι) :=
  (O ×ˢ O).filter fun p => p.1 < p.2 ∧ ∃ q ∈ A, q ∈ rows p.1 ∧ q ∈ rows p.2

theorem mem_clashPairs [LinearOrder ι] {rows : ι → Finset Q} {A : Finset Q} {O : Finset ι}
    {p : ι × ι} : p ∈ clashPairs rows A O ↔
      (p.1 ∈ O ∧ p.2 ∈ O) ∧ p.1 < p.2 ∧ ∃ q ∈ A, q ∈ rows p.1 ∧ q ∈ rows p.2 := by
  unfold clashPairs
  rw [Finset.mem_filter, Finset.mem_product]

/-- If every row of `O` is assigned one of its qubits, lying in `A`, then the number of rows
is at most the number of assigned qubits plus the number of clashing pairs. -/
theorem card_le_card_image_add_clash [LinearOrder ι] (rows : ι → Finset Q) (A : Finset Q)
    (f : ι → Q) (O : Finset ι) (hf : ∀ c ∈ O, f c ∈ A ∧ f c ∈ rows c) :
    O.card ≤ (O.image f).card + (clashPairs rows A O).card := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | insert c O hc ih =>
    have ih' := ih fun d hd => hf d (Finset.mem_insert_of_mem hd)
    have hmono : clashPairs rows A O ⊆ clashPairs rows A (insert c O) := by
      intro p hp
      rw [mem_clashPairs] at hp ⊢
      exact ⟨⟨Finset.mem_insert_of_mem hp.1.1, Finset.mem_insert_of_mem hp.1.2⟩, hp.2⟩
    rw [Finset.card_insert_of_notMem hc, Finset.image_insert]
    by_cases hfc : f c ∈ O.image f
    · obtain ⟨d, hd, hfd⟩ := Finset.mem_image.1 hfc
      have hcd : c ≠ d := fun h => hc (by rw [h]; exact hd)
      rw [Finset.insert_eq_of_mem hfc]
      have hA := (hf c (Finset.mem_insert_self c O)).1
      have hrc := (hf c (Finset.mem_insert_self c O)).2
      have hrd : f c ∈ rows d := by
        rw [← hfd]
        exact (hf d (Finset.mem_insert_of_mem hd)).2
      obtain ⟨p, hp, hpO⟩ : ∃ p, p ∈ clashPairs rows A (insert c O) ∧
          p ∉ clashPairs rows A O := by
        rcases lt_or_gt_of_ne hcd with hlt | hgt
        · refine ⟨(c, d), ?_, fun hp => hc (mem_clashPairs.1 hp).1.1⟩
          rw [mem_clashPairs]
          exact ⟨⟨Finset.mem_insert_self c O, Finset.mem_insert_of_mem hd⟩, hlt,
            f c, hA, hrc, hrd⟩
        · refine ⟨(d, c), ?_, fun hp => hc (mem_clashPairs.1 hp).1.2⟩
          rw [mem_clashPairs]
          exact ⟨⟨Finset.mem_insert_of_mem hd, Finset.mem_insert_self c O⟩, hgt,
            f c, hA, hrd, hrc⟩
      have hss : insert p (clashPairs rows A O) ⊆ clashPairs rows A (insert c O) :=
        Finset.insert_subset hp hmono
      have h1 := Finset.card_le_card hss
      rw [Finset.card_insert_of_notMem hpO] at h1
      omega
    · rw [Finset.card_insert_of_notMem hfc]
      have h1 := Finset.card_le_card hmono
      omega

/-- **C24-R16 (clash bound, "T24-2"; `fast.cpp:139-142`, prune `sz - clashes > left`).**
Let `v` have zero syndrome, `P ⊆ supp v` the selected qubits, `A` a set containing the
remaining qubits of `v` (the unbanned qubits), `O` a set of rows odd on `P`, and `e` the
number of pairs of rows of `O` with a common qubit in `A`.  Then `|O| ≤ (wt v - |P|) + e`:
if `|O| - e > left` the node is dead.  (H3 is not needed for the inequality; it is what makes
the program's table `intersect` compute `e`.) -/
theorem clash_bound [LinearOrder ι] {rows : ι → Finset Q} {v : Q → ZMod 2}
    (hv : v ∈ kerOf rows) {P A : Finset Q} (hP : P ⊆ supp v) (hA : supp v \ P ⊆ A)
    {O : Finset ι} (hodd : ∀ c ∈ O, Odd (P ∩ rows c).card) :
    O.card ≤ (wt v - P.card) + (clashPairs rows A O).card := by
  classical
  have hex : ∀ c ∈ O, ∃ q, q ∈ supp v \ P ∧ q ∈ rows c := by
    intro c hc
    have hodd' : ∑ q ∈ P, indicator (rows c) q = 1 := by
      rw [sum_indicator]
      exact ZMod.natCast_eq_one_iff_odd.2 (hodd c hc)
    obtain ⟨q, hqP, hqr, hqv⟩ :=
      exists_new_qubit_of_odd_check hv (isCheck_indicator_kerOf rows c) hP hodd'
    exact ⟨q, Finset.mem_sdiff.2 ⟨mem_supp.2 hqv, hqP⟩, indicator_ne_zero.1 hqr⟩
  rcases O.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · simp
  obtain ⟨q0, -⟩ := hex c0 hc0
  have : Nonempty Q := ⟨q0⟩
  choose! f hf using hex
  have h1 := card_le_card_image_add_clash rows A f O
    fun c hc => ⟨hA (hf c hc).1, (hf c hc).2⟩
  have h2 : (O.image f).card ≤ (supp v \ P).card :=
    Finset.card_le_card (Finset.image_subset_iff.2 fun c hc => (hf c hc).1)
  rw [Finset.card_sdiff_of_subset hP] at h2
  unfold wt
  omega

/-! ### C24-R18: row capacity from the polygon girth -/

/-- The tree of the proof of C24-R18 (and C10-R17), rooted at a row `c₀`, as level sets in the
Tanner graph restricted to `L`: level `0` contains the qubits of `L` on `c₀`, qubit levels
double, row levels do not shrink, levels are pairwise disjoint, as far as the girth allows.
This is `Code06.third_hit_core` without the assumption "at least 4 qubits on `c₀`". -/
theorem row_levels [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) (c₀ : ι) {g : ℕ}
    (hg : ∀ (x : Q ⊕ ι) (c : (tanner rows L).Walk x x), c.IsCycle → g ≤ c.length) :
    ∃ ℓ : ℕ → Finset (Q ⊕ ι),
      (L ∩ rows c₀).card ≤ (ℓ 0).card ∧
      (∀ i, i % 2 = 0 → 2 * i + 4 < g → 2 * (ℓ i).card ≤ (ℓ (i + 1)).card) ∧
      (∀ i, i % 2 = 1 → 2 * i + 4 < g → (ℓ i).card ≤ (ℓ (i + 1)).card) ∧
      (∀ i j, i ≠ j → i + j + 2 < g → Disjoint (ℓ i) (ℓ j)) ∧
      (∀ i, i % 2 = 0 → ∀ z ∈ ℓ i, ∃ q ∈ L, z = Sum.inl q) := by
  classical
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Q ⊕ ι),
      B = (L ∩ rows c₀).map ⟨Sum.inl, Sum.inl_injective⟩ := ⟨_, rfl⟩
  have hB : ∀ x ∈ B, (tanner rows L).Adj (Sum.inr c₀) x := by
    intro x hx
    rw [hBdef] at hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨(Finset.mem_inter.1 hq).1, (Finset.mem_inter.1 hq).2⟩
  have hBcard : B.card = (L ∩ rows c₀).card := by rw [hBdef, Finset.card_map]
  have hside : ∀ i, ∀ z ∈ Moore.level (tanner rows L) (Sum.inr c₀) B i,
      (i % 2 = 0 → ∃ q ∈ L, z = Sum.inl q) ∧
      (i % 2 = 1 → ∃ j, z = Sum.inr j ∧ 2 ≤ (L ∩ rows j).card) := by
    intro i z hz
    obtain ⟨p, hp, hpl, -⟩ := Moore.mem_level.1 hz
    have hpar := two_mul_countP_isLeft_support p
    have hnb : ∃ y, (tanner rows L).Adj y z := by
      rcases eq_or_exists_adj_of_mem_support p p.end_mem_support with h | h
      · exfalso
        rw [h] at hz
        exact Moore.root_notMem_level (Sum.inr c₀) B i hz
      · exact h
    obtain ⟨y, hy⟩ := hnb
    rcases z with q | j
    · refine ⟨fun _ => ⟨q, mem_of_tanner_adj_inl hy, rfl⟩, fun hi => ?_⟩
      exfalso
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true] at hpar
      omega
    · refine ⟨fun hi => ?_, fun _ => ⟨j, rfl, ?_⟩⟩
      · exfalso
        simp only [Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true] at hpar
        omega
      · obtain ⟨q, hqL, hqj⟩ := exists_mem_of_tanner_adj_inr hy
        have hpos : 0 < (L ∩ rows j).card :=
          Finset.card_pos.2 ⟨q, Finset.mem_inter.2 ⟨hqL, hqj⟩⟩
        obtain ⟨k, hk⟩ := hL j
        omega
  refine ⟨Moore.level (tanner rows L) (Sum.inr c₀) B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hBcard]
    exact Finset.card_le_card (Moore.subset_level_zero hB)
  · intro i hi hlt
    refine level_succ_card_local (d := 2) hg (Sum.inr c₀) B i ?_ hlt
    intro w hw
    obtain ⟨q, hqL, rfl⟩ := (hside i w hw).1 hi
    rw [tanner_degree_inl hqL]
    exact hdeg q hqL
  · intro i hi hlt
    have h1 := level_succ_card_local (d := 1) hg (Sum.inr c₀) B i (by
      intro w hw
      obtain ⟨j, rfl, hj⟩ := (hside i w hw).2 hi
      rw [tanner_degree_inr]
      exact hj) hlt
    omega
  · intro i j hij hlt
    exact Moore.level_disjoint hg (Sum.inr c₀) B hij hlt
  · intro i hi z hz
    exact (hside i z hz).1 hi

/-- **C24-R18 (row capacity, "T24-3"; `fast.cpp:195-196`).**  Let every qubit of the
zero-syndrome set `L` lie on at least 3 rows and let no polygon inside `L` have fewer than `g`
qubits.  If the row `c₀` contains `h` qubits of `L`, then `h (2 ^ ⌊g/2⌋ - 1) ≤ |L|`.  (H3 is
not a hypothesis.)  For `h = 4` and `g = 6, 8` this is the first and third bound of
C10-R17 (28, 60). -/
theorem row_capacity [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) (c₀ : ι) {g : ℕ}
    (hgirth : ¬ HasPolygon rows L (g - 1)) :
    (L ∩ rows c₀).card * (2 ^ (g / 2) - 1) ≤ L.card := by
  classical
  obtain ⟨ℓ, h0, hev, hodd, hdisj, hq⟩ := row_levels hdeg hL c₀ (g := 2 * (g - 1) + 1)
    (fun x c hc => lt_length_of_not_hasPolygon hgirth c hc)
  have hgrow : ∀ t, t < g / 2 → (L ∩ rows c₀).card * 2 ^ t ≤ (ℓ (2 * t)).card := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using h0
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hev (2 * t) (by omega) (by omega)
      have h3 := hodd (2 * t + 1) (by omega) (by omega)
      have e : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
      rw [e, pow_succ]
      calc (L ∩ rows c₀).card * (2 ^ t * 2) = 2 * ((L ∩ rows c₀).card * 2 ^ t) := by ring
        _ ≤ 2 * (ℓ (2 * t)).card := Nat.mul_le_mul_left 2 h1
        _ ≤ (ℓ (2 * t + 1)).card := h2
        _ ≤ (ℓ (2 * t + 1 + 1)).card := h3
  have hsubL : ∀ t, ℓ (2 * t) ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro t z hz
    obtain ⟨q, hqL, rfl⟩ := hq (2 * t) (by omega) z hz
    exact Finset.mem_map.2 ⟨q, hqL, rfl⟩
  have hdisj' : ((range (g / 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint fun t => ℓ (2 * t) := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    exact hdisj (2 * a) (2 * b) (by omega) (by omega)
  have hcard : ∑ t ∈ range (g / 2), (ℓ (2 * t)).card ≤ L.card := by
    rw [← Finset.card_biUnion hdisj']
    have h1 : ((range (g / 2)).biUnion fun t => ℓ (2 * t)).card
        ≤ (L.map ⟨Sum.inl, Sum.inl_injective⟩).card :=
      Finset.card_le_card (Finset.biUnion_subset.2 fun t _ => hsubL t)
    rwa [Finset.card_map] at h1
  have hsum : (L ∩ rows c₀).card * (2 ^ (g / 2) - 1)
      ≤ ∑ t ∈ range (g / 2), (ℓ (2 * t)).card := by
    rw [← Moore.sum_two_pow, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => hgrow t (Finset.mem_range.1 ht)
  exact hsum.trans hcard

/-- **C24-R18 (`row_limit`).**  Under the hypotheses of `row_capacity` with `g ≥ 2`: if
`|L| ≤ W`, every row contains at most `2 ⌊W / (2 (2 ^ ⌊g/2⌋ - 1))⌋` qubits of `L`
(`fast.cpp:196`). -/
theorem card_inter_row_le_row_limit [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) (c₀ : ι) {g W : ℕ} (hg2 : 2 ≤ g)
    (hgirth : ¬ HasPolygon rows L (g - 1)) (hW : L.card ≤ W) :
    (L ∩ rows c₀).card ≤ 2 * (W / (2 * (2 ^ (g / 2) - 1))) := by
  have h1 := row_capacity hdeg hL c₀ hgirth
  have hpow : 2 ≤ 2 ^ (g / 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨a, ha⟩ := hL c₀
  have hpos : 0 < 2 * (2 ^ (g / 2) - 1) := by omega
  have h2 : a ≤ W / (2 * (2 ^ (g / 2) - 1)) := by
    rw [Nat.le_div_iff_mul_le hpos]
    calc a * (2 * (2 ^ (g / 2) - 1)) = (a + a) * (2 ^ (g / 2) - 1) := by ring
      _ = (L ∩ rows c₀).card * (2 ^ (g / 2) - 1) := by rw [ha]
      _ ≤ L.card := h1
      _ ≤ W := hW
  omega

/-- **C24-R18 at the decisive weight.**  `|L| ≤ 22`: a root of size 4 or 5 (`k(L) ≥ 4`) allows
at most 6 qubits of `L` on a row, a root of size 6 (`k(L) ≥ 6`) at most 2. -/
theorem row_limit_22 [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) (c₀ : ι) (hW : L.card ≤ 22) :
    (¬ HasPolygon rows L 3 → (L ∩ rows c₀).card ≤ 6) ∧
    (¬ HasPolygon rows L 5 → (L ∩ rows c₀).card ≤ 2) := by
  constructor
  · intro h
    have h1 := card_inter_row_le_row_limit hdeg hL c₀ (g := 4) (W := 22) (by omega) h hW
    norm_num at h1
    exact h1
  · intro h
    have h1 := card_inter_row_le_row_limit hdeg hL c₀ (g := 6) (W := 22) (by omega) h hW
    norm_num at h1
    exact h1

/-- **C24-R18 (the ban, `fast.cpp:75`).**  If the target `L ⊇ s` has at most `lim` qubits on
the row `c` and `lim` of them are already selected, no further qubit of `c` is in `L`. -/
theorem not_mem_of_row_full {rows : ι → Finset Q} {L s : Finset Q} (hs : s ⊆ L) {c : ι}
    {lim : ℕ} (hlim : (L ∩ rows c).card ≤ lim) (hfull : lim ≤ (s ∩ rows c).card) {q : Q}
    (hqc : q ∈ rows c) (hqs : q ∉ s) : q ∉ L := by
  intro hqL
  have hsub : insert q (s ∩ rows c) ⊆ L ∩ rows c := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_inter.2 ⟨hqL, hqc⟩
    · exact Finset.mem_inter.2 ⟨hs (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem fun h => hqs (Finset.mem_inter.1 h).1] at h1
  omega

/-! ### C24-R21: a tight packing restricts the branching -/

/-- **C24-R21 ("T24-4"; `fast.cpp:155-163`).**  At a node with `t` packed cuts
(`Code06.Packed`), if the target `v ⊇ P` has at most `t` further qubits (`packed == left`),
every remaining qubit of `v` lies in the charged set `Ch`. -/
theorem packed_tight {K : Submodule (ZMod 2) (Q → ZMod 2)} {P E Ch : Finset Q} {t : ℕ}
    (h : Packed K P E Ch t) {v : Q → ZMod 2} (hv : v ∈ K) (hP : P ⊆ supp v)
    (hE : ∀ q ∈ E, v q = 0) (ht : wt v ≤ P.card + t) : supp v \ P ⊆ Ch := by
  classical
  obtain ⟨κ, inst, r, D, hcard, hr, hodd, hdisj, hcov, hsub⟩ := h
  choose f hfP hfr hfv using fun k => exists_new_qubit_of_odd_check hv (hr k) hP (hodd k)
  have hfD : ∀ k, f k ∈ D k := fun k =>
    hcov k (f k) (hfP k) (fun hE' => hfv k (hE _ hE')) (hfr k)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i j hne) (hfD i) (by rw [hij]; exact hfD j)
  have himg : (Finset.univ.image f).card = t := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  have hsubR : Finset.univ.image f ⊆ supp v \ P := by
    intro q hq
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.mem_sdiff.2 ⟨mem_supp.2 (hfv k), hfP k⟩
  have hcardR : (supp v \ P).card ≤ (Finset.univ.image f).card := by
    rw [himg, Finset.card_sdiff_of_subset hP]
    unfold wt at ht
    omega
  have heq : Finset.univ.image f = supp v \ P := Finset.eq_of_subset_of_card_le hsubR hcardR
  intro q hq
  rw [← heq] at hq
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
  exact hsub k (hfD k)

/-- **C24-R21 (the restricted pivot row).**  In the situation of `packed_tight`, an odd row `c`
has a qubit of `v` outside `P`, and all such qubits are charged: the candidates of the pivot
row may be restricted to `reserved[c] ∩ A` (`allowed`), and an empty mask prunes the node. -/
theorem exists_new_qubit_in_charged {rows : ι → Finset Q} {P E Ch : Finset Q} {t : ℕ}
    (h : Packed (kerOf rows) P E Ch t) {v : Q → ZMod 2} (hv : v ∈ kerOf rows)
    (hP : P ⊆ supp v) (hE : ∀ q ∈ E, v q = 0) (ht : wt v ≤ P.card + t) {c : ι}
    (hodd : Odd (P ∩ rows c).card) :
    (∃ q, q ∈ rows c ∧ q ∈ Ch ∧ q ∉ P ∧ q ∉ E ∧ v q ≠ 0) ∧
      ∀ q ∈ rows c, q ∉ P → v q ≠ 0 → q ∈ Ch ∧ q ∉ E := by
  have htight := packed_tight h hv hP hE ht
  have hodd' : ∑ q ∈ P, indicator (rows c) q = 1 := by
    rw [sum_indicator]
    exact ZMod.natCast_eq_one_iff_odd.2 hodd
  obtain ⟨q, hqP, hqr, hqv⟩ :=
    exists_new_qubit_of_odd_check hv (isCheck_indicator_kerOf rows c) hP hodd'
  refine ⟨⟨q, indicator_ne_zero.1 hqr, htight (Finset.mem_sdiff.2 ⟨mem_supp.2 hqv, hqP⟩), hqP,
    fun hqE => hqv (hE q hqE), hqv⟩, fun q' _ hq'P hq'v => ⟨?_, fun hqE => hq'v (hE q' hqE)⟩⟩
  exact htight (Finset.mem_sdiff.2 ⟨mem_supp.2 hq'v, hq'P⟩)

/-! ### C24-R1, C24-R4, C24-R5: the affine symmetry and the stabilizer rule -/

/-- **C24-R1 (H4, the algebraic part; `prepare.py:21`).**  If
`(a - 1) o_{jb} = (a_{jb} - 1) o`, the affine map `t ↦ a t + o` sends the entry
`a_{jb} i + o_{jb}` of row `i` to the entry of row `a i + o`. -/
theorem affine_commute {R : Type*} [CommRing R] {a o ajb ojb : R}
    (h : (a - 1) * ojb = (ajb - 1) * o) (i : R) :
    a * (ajb * i + ojb) + o = ajb * (a * i + o) + ojb := by
  linear_combination h

theorem permute_mul (σ τ : Equiv.Perm Q) (v : Q → ZMod 2) :
    permute (σ * τ) v = permute σ (permute τ v) := rfl

theorem permute_one (v : Q → ZMod 2) : permute (1 : Equiv.Perm Q) v = v := rfl

/-- **C24-R4.**  The powers of a symmetry of the sector are symmetries (the group `⟨σ⟩` of
`fast.cpp:31-33`). -/
theorem isAut_pow {C : Sector Q} {σ : Equiv.Perm Q} (hσ : C.IsAut σ) (j : ℕ) :
    C.IsAut (σ ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact ⟨fun v => by rw [permute_one], fun v => by rw [permute_one]⟩
  | succ j ih =>
    rw [pow_succ]
    exact ⟨fun v => by rw [permute_mul, ih.K, hσ.K], fun v => by rw [permute_mul, ih.S, hσ.S]⟩

/-- **C24-R4.**  The powers of a permutation that permutes the rows permute the rows, so
they map polygons to polygons (`Code06.hasPolygon_map_iff`). -/
theorem permutesRows_pow {rows : ι → Finset Q} {σ : Equiv.Perm Q} (hσ : PermutesRows rows σ)
    (j : ℕ) : PermutesRows rows (σ ^ j) := by
  obtain ⟨τ, hτ⟩ := hσ
  refine ⟨τ ^ j, ?_⟩
  induction j with
  | zero =>
    intro i q
    simp
  | succ j ih =>
    intro i q
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hτ]

/-- **C24-R5 (stabilizer rule without tie-break; `fast.cpp:78`, `:82`).**  Let `v` be a
logical of least weight, `g` a stabilizer and `s ⊆ supp v` the selected qubits.  If `s`
already contains half of `g` (6 of the 12 qubits of a generator row), no further qubit of `g`
is in `v`. -/
theorem not_mem_of_generator_half {C : Sector Q} {v g : Q → ZMod 2} (hv : C.IsMinLogical v)
    (hg : g ∈ C.S) {s : Finset Q} (hs : s ⊆ supp v) (hfull : wt g ≤ 2 * (s ∩ supp g).card)
    {q : Q} (hqg : q ∈ supp g) (hqs : q ∉ s) : v q = 0 := by
  by_contra hq
  have h1 := hv.two_mul_inter_le hg
  have hsub : insert q (s ∩ supp g) ⊆ supp v ∩ supp g := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_inter.2 ⟨mem_supp.2 hq, hqg⟩
    · exact Finset.mem_inter.2 ⟨hs (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem fun h => hqs (Finset.mem_inter.1 h).1] at h2
  omega

/-! ### C24-R13: the anchor of a root is the least element of its `σ`-orbit -/

section Orbit

variable {α : Type*} [Fintype α] [LinearOrder α]

open Classical in
/-- `μ(q)`: the least element of the orbit of `q` under the powers of `σ`
(`orbit_minimum`, `fast.cpp:31-33`). -/
noncomputable def orbMin (σ : Equiv.Perm α) (q : α) : α :=
  (univ.filter fun x => ∃ j : ℕ, (σ ^ j) q = x).min'
    ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, 0, by simp⟩⟩

theorem orbMin_mem (σ : Equiv.Perm α) (q : α) : ∃ j : ℕ, (σ ^ j) q = orbMin σ q := by
  classical
  have h := Finset.min'_mem (univ.filter fun x => ∃ j : ℕ, (σ ^ j) q = x)
    ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, 0, by simp⟩⟩
  exact (Finset.mem_filter.1 h).2

theorem orbMin_le (σ : Equiv.Perm α) (q : α) (j : ℕ) : orbMin σ q ≤ (σ ^ j) q := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, rfl⟩)

theorem orbMin_apply (σ : Equiv.Perm α) (q : α) : orbMin σ (σ q) = orbMin σ q := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := orbMin_mem σ q
    have hN : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have h1 : (σ ^ (j + orderOf σ - 1)) (σ q) = (σ ^ j) q := by
      have e : (σ ^ (j + orderOf σ - 1)) (σ q) = (σ ^ (j + orderOf σ - 1 + 1)) q := by
        rw [pow_succ, Equiv.Perm.mul_apply]
      rw [e, show j + orderOf σ - 1 + 1 = j + orderOf σ from by omega, pow_add, hN, mul_one]
    rw [← hj, ← h1]
    exact orbMin_le σ (σ q) _
  · obtain ⟨j, hj⟩ := orbMin_mem σ (σ q)
    have h1 : (σ ^ (j + 1)) q = (σ ^ j) (σ q) := by rw [pow_succ, Equiv.Perm.mul_apply]
    rw [← hj, ← h1]
    exact orbMin_le σ q _

/-- `μ` is constant on orbits. -/
theorem orbMin_pow (σ : Equiv.Perm α) (j : ℕ) (q : α) : orbMin σ ((σ ^ j) q) = orbMin σ q := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, orbMin_apply, ih]

/-- **C24-R13 (anchor).**  Some power of `σ` moves a given qubit to the least element of its
orbit (`μ(r) = r`); so a translate of a polygon contains an orbit minimum `r`, and all its
qubits have `μ ≥ r` when the qubit moved is one of least `μ` (`orbMin_pow`). -/
theorem exists_pow_anchor (σ : Equiv.Perm α) (a : α) :
    ∃ j : ℕ, orbMin σ ((σ ^ j) a) = (σ ^ j) a := by
  obtain ⟨j, hj⟩ := orbMin_mem σ a
  exact ⟨j, by rw [orbMin_pow, hj]⟩

end Orbit

/-- **C24-R13 (root enumeration modulo `σ`, for the model of the recursion).**  An instance of
`Code06.roots_complete_of_model` with the group `⟨σ⟩`, the orbit minimum `μ` in the place of
the fibre index, start vertices `r` with `μ(r) = r` (`fast.cpp:291`), the vertex filter
`μ(x) ≥ μ(r)` and a distance table that is a lower bound for distances `≤ gmax` (the truncated
table of `fast.cpp:292-297`).  Qubits are numbered, `Q = Fin n`.  Every chordless polygon with
at most `gmax` qubits has a translate under a power of `σ` among the sets emitted by the model.
The orientation test (`first < q`, `fast.cpp:191`) is not part of the model: it selects one of
the two traversals of the same vertex set. -/
theorem roots_complete_orbit_min {n : ℕ} {rows : ι → Finset (Fin n)} (hsq : SquareFree rows)
    (σ : Equiv.Perm (Fin n)) (hperm : PermutesRows rows σ) (dist : Fin n → Fin n → ℕ)
    (gmax : ℕ)
    (hdist : ∀ r x (w : (qubitGraph rows univ).Walk x r), w.length ≤ gmax →
      dist r x ≤ w.length)
    (Roots : Set (Finset (Fin n)))
    (hRootsDef : ∀ r S, orbMin σ r = r →
      Emitted rows (fun size x => ((orbMin σ r : Fin n) : ℕ) ≤ ((orbMin σ x : Fin n) : ℕ) ∧
        size + 1 + (dist r x - 1) ≤ gmax) gmax r S → S ∈ Roots) :
    ∀ (x : Fin n ⊕ ι) (c : (tanner rows univ).Walk x x), c.IsCycle → Chordless rows c →
      c.length ≤ 2 * gmax → ∃ j : ℕ, (qubitsOf c).map (σ ^ j).toEmbedding ∈ Roots := by
  intro x c hc hch hl
  obtain ⟨τ, ⟨j, rfl⟩, hτ⟩ := roots_complete_of_model hsq (Set.range fun j : ℕ => σ ^ j)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      refine ⟨j + i, ?_⟩
      show σ ^ (j + i) = (σ ^ i).trans (σ ^ j)
      rw [pow_add]
      rfl)
    (by
      rintro _ ⟨j, rfl⟩
      exact permutesRows_pow hperm j)
    (fun x => ((orbMin σ x : Fin n) : ℕ))
    (by
      rintro _ ⟨j, rfl⟩ x
      show ((orbMin σ ((σ ^ j) x) : Fin n) : ℕ) = orbMin σ x
      rw [orbMin_pow])
    (fun r => orbMin σ r = r)
    (fun a => by
      obtain ⟨j, hj⟩ := exists_pow_anchor σ a
      exact ⟨σ ^ j, ⟨j, rfl⟩, hj⟩)
    dist gmax hdist id
    (fun S => ⟨σ ^ 0, ⟨0, rfl⟩, by
      ext q
      simp only [pow_zero, id, Finset.mem_map_equiv]
      exact Iff.rfl⟩)
    Roots hRootsDef x c hc hch hl
  exact ⟨j, hτ⟩

/-! ### C24-R13: the orientation test -/

/-- **C24-R13 (orientation, `fast.cpp:191`, `first < q`).**  If `q 0, …, q (k-1)` with rows
`c 0, …, c (k-1)` is a chordless polygon in the sense of `Code06.IsPolygon`, so is the same
polygon read from `q 0` in the other direction: qubits `q 0, q (k-1), …, q 1` and rows
`c (k-1), c (k-2), …, c 0`. -/
theorem isPolygon_reverse {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) :
    IsPolygon rows k (fun i => q ((k - i) % k)) (fun i => c ((k - 1 - i) % k)) := by
  have h3 := h.three
  have ha : ∀ i, i < k → (k - i) % k = if i = 0 then 0 else k - i := by
    intro i hi
    split_ifs with h0
    · subst h0
      simp
    · exact Nat.mod_eq_of_lt (by omega)
  have hb : ∀ i, i < k → (k - 1 - i) % k = k - 1 - i := fun i hi =>
    Nat.mod_eq_of_lt (by omega)
  have hs : ∀ i, i < k → (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
    intro i hi
    split_ifs with h1
    · rw [h1, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hlt : ∀ i, (k - i) % k < k := fun i => Nat.mod_lt _ (by omega)
  have L1 : ∀ i j, i < k → j < k →
      ((k - j) % k = ((k - i) % k + 1) % k ↔ i = (j + 1) % k) := by
    intro i j hi hj
    have e4 := hs _ (hlt i)
    have e1 := ha i hi
    rw [e4, ha j hj, hs j hj]
    clear e4
    generalize (k - i) % k = A at e1 ⊢
    split_ifs at e1 ⊢ <;> constructor <;> intro hh <;> first | omega | contradiction
  have L2 : ∀ i j, i < k → j < k → i = (j + 1) % k → (k - i) % k = (k - 1 - j) % k := by
    intro i j hi hj hij
    rw [hs j hj] at hij
    rw [ha i hi, hb j hj]
    split_ifs at hij ⊢ <;> omega
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hq
    have h1 := h.inj _ (hlt i) _ (hlt j) hq
    rw [ha i hi, ha j hj] at h1
    split_ifs at h1 <;> omega
  · intro i hi j hj hc
    have h1 := h.rows_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hc
    rw [hb i hi, hb j hj] at h1
    omega
  · intro i hi
    show q ((k - i) % k) ∈ rows (c ((k - 1 - i) % k))
    have h1 := h.mem_right (k - 1 - i) (by omega)
    have h2 : (k - 1 - i + 1) % k = (k - i) % k := by
      rw [hs (k - 1 - i) (by omega), ha i hi]
      split_ifs <;> omega
    rw [h2] at h1
    rw [hb i hi]
    exact h1
  · intro i hi
    show q ((k - (i + 1) % k) % k) ∈ rows (c ((k - 1 - i) % k))
    have h1 := h.mem_left (k - 1 - i) (by omega)
    have h2 : (k - (i + 1) % k) % k = k - 1 - i := by
      rw [hs i hi]
      split_ifs with h4
      · rw [Nat.sub_zero, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    rw [h2, hb i hi]
    exact h1
  · intro r i hi j hj hij hqi hqj
    have hne : (k - i) % k ≠ (k - j) % k := by
      rw [ha i hi, ha j hj]
      split_ifs <;> omega
    rcases h.only r _ (hlt i) _ (hlt j) hne hqi hqj with ⟨hr, hidx⟩ | ⟨hr, hidx⟩
    · have h1 := (L1 i j hi hj).1 hidx
      exact Or.inr ⟨by rw [hr, L2 i j hi hj h1], h1⟩
    · have h1 := (L1 j i hj hi).1 hidx
      exact Or.inl ⟨by rw [hr, L2 j i hj hi h1], h1⟩

/-- **C24-R13 (orientation, continued).**  The two numberings of a chordless polygon from
its anchor `q 0` have the same vertex set, and for one of them the second qubit is smaller
than the last: the orientation test discards a name of a root, never a root. -/
theorem exists_oriented [LinearOrder Q] {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q}
    {c : ℕ → ι} (h : IsPolygon rows k q c) :
    ∃ (q' : ℕ → Q) (c' : ℕ → ι), IsPolygon rows k q' c' ∧ q' 0 = q 0 ∧
      (Finset.range k).image q' = (Finset.range k).image q ∧ q' 1 < q' (k - 1) := by
  have h3 := h.three
  have hne : q 1 ≠ q (k - 1) := fun heq => by
    have := h.inj 1 (by omega) (k - 1) (by omega) heq
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨q, c, h, rfl, rfl, hlt⟩
  · refine ⟨fun i => q ((k - i) % k), fun i => c ((k - 1 - i) % k), isPolygon_reverse h, ?_, ?_,
      ?_⟩
    · show q ((k - 0) % k) = q 0
      rw [Nat.sub_zero, Nat.mod_self]
    · ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(k - i) % k, Nat.mod_lt _ (by omega), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(k - j) % k, Nat.mod_lt _ (by omega), ?_⟩
        congr 1
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · simp
        · rw [Nat.mod_eq_of_lt (a := k - j) (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    · show q ((k - 1) % k) < q ((k - (k - 1)) % k)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have e : k - (k - 1) = 1 := by omega
      rw [e]
      exact hgt

/-! ### The root of the search at cutoff 22 -/

/-- **Completeness theorem of code24 (section A.3), root part, at the decisive cutoff
`W = 22`.**  An instance of `Code06.exists_lexMin_rooted` with the group `⟨σ⟩` (C24-R4), no
secondary weight, and `gmax = 6` justified by the trace argument (C24-R9,
`hasPolygon_six_of_card_le_22`); H9 (C24-R12) removes the roots of size 3.

If a logical of weight `≤ 22` exists, there are a logical `v` of least weight, `wt v ≤ 22`,
and an enumerated root `R ⊆ supp v` such that no polygon inside `supp v` has fewer qubits
than `R`.  `hRoots` is the statement about the enumeration (C24-R13): every chordless polygon
with 4, 5 or 6 qubits has a translate under a power of `σ` among the roots. -/
theorem exists_minLogical_rooted_22 [Fintype ι] {C : Sector Q} (rows : ι → Finset Q)
    (hK : C.K ≤ kerOf rows) (hdeg : ∀ q, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hsq : SquareFree rows) (hH9 : ¬ HexPattern rows) (σ : Equiv.Perm Q) (hσ : C.IsAut σ)
    (hperm : PermutesRows rows σ) (Roots : Set (Finset Q))
    (hRoots : ∀ (x : Q ⊕ ι) (c : (tanner rows univ).Walk x x), c.IsCycle → Chordless rows c →
      8 ≤ c.length → c.length ≤ 12 → ∃ j : ℕ, (qubitsOf c).map (σ ^ j).toEmbedding ∈ Roots)
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ 22) :
    ∃ v, C.IsMinLogical v ∧ wt v ≤ 22 ∧ ∃ R ∈ Roots, R ⊆ supp v ∧
      ∀ (x : Q ⊕ ι) (c : (tanner rows (supp v)).Walk x x), c.IsCycle →
        2 * R.card ≤ c.length := by
  obtain ⟨v, hv, hw, hR⟩ := exists_lexMin_rooted (C := C) rows hK hsq (fun _ => 0)
    (Set.range fun j : ℕ => σ ^ j) ⟨σ ^ 0, 0, rfl⟩
    (by
      rintro _ ⟨j, rfl⟩
      exact isAut_pow hσ j)
    (fun _ _ _ => rfl)
    (by
      rintro _ ⟨j, rfl⟩
      exact permutesRows_pow hperm j)
    (W := 22) (gmax := 6)
    (fun L hne hcl hcard =>
      hasPolygon_six_of_card_le_22 (fun q _ => hdeg q) hsq hcl hne hcard)
    Roots
    (fun x c hc hch hl => by
      have h3 : ¬ HasPolygon rows univ 3 := not_hasPolygon_three_of_no_hexPattern hsq hH9 univ
      have h7 := lt_length_of_not_hasPolygon h3 c hc
      have h2 := two_mul_card_qubitsOf hc
      obtain ⟨j, hj⟩ := hRoots x c hc hch (by omega) (by omega)
      exact ⟨σ ^ j, ⟨j, rfl⟩, hj⟩)
    h
  exact ⟨v, hv.isMinLogical, hw, hR⟩

end QEDVerify.Code24

#print axioms QEDVerify.Code24.not_cubic_girth7_card22
#print axioms QEDVerify.Code24.exists_cycle_le_six_of_cubic_card_22
#print axioms QEDVerify.Code24.exists_cycle_le_six_of_card_le_22
#print axioms QEDVerify.Code24.hasPolygon_six_of_card_le_22
#print axioms QEDVerify.Code24.hexPattern_of_hasPolygon_three
#print axioms QEDVerify.Code24.not_hasPolygon_three_of_no_hexPattern
#print axioms QEDVerify.Code24.hasPolygon_three_of_hexPattern
#print axioms QEDVerify.Code24.clash_bound
#print axioms QEDVerify.Code24.row_capacity
#print axioms QEDVerify.Code24.card_inter_row_le_row_limit
#print axioms QEDVerify.Code24.row_limit_22
#print axioms QEDVerify.Code24.not_mem_of_row_full
#print axioms QEDVerify.Code24.packed_tight
#print axioms QEDVerify.Code24.exists_new_qubit_in_charged
#print axioms QEDVerify.Code24.affine_commute
#print axioms QEDVerify.Code24.isAut_pow
#print axioms QEDVerify.Code24.permutesRows_pow
#print axioms QEDVerify.Code24.not_mem_of_generator_half
#print axioms QEDVerify.Code24.orbMin_pow
#print axioms QEDVerify.Code24.exists_pow_anchor
#print axioms QEDVerify.Code24.roots_complete_orbit_min
#print axioms QEDVerify.Code24.isPolygon_reverse
#print axioms QEDVerify.Code24.exists_oriented
#print axioms QEDVerify.Code24.exists_minLogical_rooted_22
