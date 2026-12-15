/-
Rule lemmas for code25 ("empty-check shortening": `prefix.cpp`, `window_audit.cpp`) and code23
("two-layer pieces": `layer_search.cpp`).

Rule catalogue: `verification/rules/BY_CODE.md` (C25-R1 … C25-R9,
C23-R1 … C23-R12, Lean targets P11 … P19).

Only the rules that are mathematical statements and are not already in the shared library
(`Basic`, `Minimality`, `Cuts`, `Symmetry`, `Decompose`) or in `Code06.lean` are proved here:

namespace `QEDVerify.Code25`
* `two_mul_occupied_le` — C25-R3 (P11): a zero-syndrome word occupies at most `δ |v| / 2` rows.
* `cycle_lemma_periodic`, `cycle_lemma` — C25-R4 (P12): some rotation has every prefix sum
  at most its share of the total.
* `prefix_caps_of_rotation` — C25-R4, the form the program uses (`cap_j = ⌊δ W j / (2 m)⌋`).
* `span_shorten_step`, `vanishes_of_no_pivot` — C25-R5 (a) (P14): one step of `intersect_zero`.
* `exists_translate_le_avg`, `exists_rotation_le` — C25-R8 (P13): averaging over rotations.
* `window_cap` — C25-R8, the form the program uses (`⌊w T / m⌋` occupied window rows).

namespace `QEDVerify.Code23`
* `min_cost_le` — C23-R2 (b) (P15): the cheaper projection costs at most the weight.
* `mem_kerOf_layers` — C23-R2 (a) (P16): zero syndrome layer by layer.
* `isLogical_of_supp_subset`, `exists_logical_in_P0` — C23-R3 (P17): pure words.
* `card_odd_le_three_mul` — C23-R6: counting prune with degree three.
* `price_bound` — C23-R7 (P19).
* `exists_minimal_decomposition` — C23-R9 (a) (P18): disjoint minimal pieces.
* `no_private_piece` — C23-R9 (b): a minimal piece of the cheap projection has a shared qubit.

No `sorry`.
-/
import QEDVerify

namespace QEDVerify.Code25

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ### Parity as a cardinality -/

theorem parityOn_eq_card (s : Finset Q) (w : Q → ZMod 2) :
    parityOn s w = ((s ∩ supp w).card : ZMod 2) := by
  unfold parityOn
  have h : ∀ q ∈ s, w q = if q ∈ supp w then 1 else 0 := by
    intro q _
    by_cases hq : q ∈ supp w
    · rw [ite_eq_left hq]
      exact zmod2_ne_zero.1 (mem_supp.1 hq)
    · rw [ite_eq_right hq]
      by_contra h
      exact hq (mem_supp.2 h)
  rw [Finset.sum_congr rfl h, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- A zero-syndrome word meets every row in an even number of qubits. -/
theorem even_inter_of_mem_kerOf {ι : Type*} (rows : ι → Finset Q) {v : Q → ZMod 2}
    (hv : v ∈ kerOf rows) (i : ι) : Even (rows i ∩ supp v).card := by
  have h : parityOn (rows i) v = 0 := hv i
  rw [parityOn_eq_card] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-! ### C25-R3: at most `δ |v| / 2` rows are occupied -/

/-- **C25-R3 (P11).**  If every qubit lies on at most `δ` rows, a zero-syndrome word `v` meets
at most `δ · |v| / 2` rows. -/
theorem two_mul_occupied_le {ι : Type*} [Fintype ι] (rows : ι → Finset Q) (δ : ℕ)
    (hdeg : ∀ q, (univ.filter fun i => q ∈ rows i).card ≤ δ) {v : Q → ZMod 2}
    (hv : v ∈ kerOf rows) :
    2 * (univ.filter fun i => (rows i ∩ supp v).Nonempty).card ≤ δ * wt v := by
  classical
  -- every occupied row holds at least two qubits of `v`
  have h1 : ∀ i ∈ univ.filter fun i => (rows i ∩ supp v).Nonempty, 2 ≤ (rows i ∩ supp v).card := by
    intro i hi
    have hne : (rows i ∩ supp v).Nonempty := (Finset.mem_filter.1 hi).2
    have hpos : 0 < (rows i ∩ supp v).card := Finset.card_pos.2 hne
    obtain ⟨k, hk⟩ := even_inter_of_mem_kerOf rows hv i
    omega
  have h2 : (univ.filter fun i => (rows i ∩ supp v).Nonempty).card * 2 ≤
      ∑ i ∈ univ.filter fun i => (rows i ∩ supp v).Nonempty, (rows i ∩ supp v).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum h1
  have h3 : ∑ i ∈ univ.filter fun i => (rows i ∩ supp v).Nonempty, (rows i ∩ supp v).card ≤
      ∑ i : ι, (rows i ∩ supp v).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- double counting
  have h4 : ∑ i : ι, (rows i ∩ supp v).card =
      ∑ q ∈ supp v, (univ.filter fun i => q ∈ rows i).card := by
    have e1 : ∀ i : ι, (rows i ∩ supp v).card = ∑ q ∈ supp v, if q ∈ rows i then 1 else 0 := by
      intro i
      rw [Finset.sum_boole, Finset.inter_comm, Finset.filter_mem_eq_inter]
      simp
    have e2 : ∀ q : Q, (univ.filter fun i => q ∈ rows i).card = ∑ i : ι, if q ∈ rows i then 1 else 0 := by
      intro q
      rw [Finset.sum_boole]
      simp
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_comm,
      Finset.sum_congr rfl (fun q _ => (e2 q).symm)]
  have h5 : ∑ q ∈ supp v, (univ.filter fun i => q ∈ rows i).card ≤ (supp v).card * δ := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun q _ => hdeg q)
  unfold wt
  rw [h4] at h3
  nlinarith [h2, h3, h5]

/-! ### C25-R4: the cycle lemma -/

/-- **C25-R4 (P12), for a periodic sequence.**  Let `a` have period `m > 0` and let
`T = a 0 + … + a (m-1)`.  There is a start `r < m` such that every `j ≤ m` consecutive terms
from `r` sum to at most `j T / m`. -/
theorem cycle_lemma_periodic {m : ℕ} (hm : 0 < m) (a : ℕ → ℕ) (hper : ∀ i, a (i + m) = a i) :
    ∃ r, r < m ∧ ∀ j, j ≤ m →
      m * ∑ i ∈ range j, a (r + i) ≤ j * ∑ i ∈ range m, a i := by
  -- prefix sums and the potential `P t = m · S t - t · S m`
  let S : ℕ → ℤ := fun t => ∑ i ∈ range t, (a i : ℤ)
  let P : ℕ → ℤ := fun t => (m : ℤ) * S t - (t : ℤ) * S m
  have hS_add : ∀ s t, S (s + t) = S s + ∑ i ∈ range t, (a (s + i) : ℤ) := by
    intro s t
    exact Finset.sum_range_add (fun i => (a i : ℤ)) s t
  have hS_per : ∀ t, S (m + t) = S m + S t := by
    intro t
    rw [hS_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm m i, hper]
  have hP_per : ∀ t, P (m + t) = P t := by
    intro t
    show (m : ℤ) * S (m + t) - ((m + t : ℕ) : ℤ) * S m = (m : ℤ) * S t - (t : ℤ) * S m
    rw [hS_per]
    push_cast
    ring
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (range m) P ⟨0, Finset.mem_range.2 hm⟩
  refine ⟨r, Finset.mem_range.1 hr, ?_⟩
  intro j hj
  have hle : P (r + j) ≤ P r := by
    by_cases h : r + j < m
    · exact hmax _ (Finset.mem_range.2 h)
    · have hlt : r + j - m < m := by
        have := Finset.mem_range.1 hr
        omega
      have e : r + j = m + (r + j - m) := by omega
      rw [e, hP_per]
      exact hmax _ (Finset.mem_range.2 hlt)
  have hsum : ((∑ i ∈ range j, a (r + i) : ℕ) : ℤ) = S (r + j) - S r := by
    rw [hS_add]
    push_cast
    ring
  have hT : ((∑ i ∈ range m, a i : ℕ) : ℤ) = S m := by
    show _ = ∑ i ∈ range m, (a i : ℤ)
    push_cast
    rfl
  have key : (m : ℤ) * (S (r + j) - S r) ≤ (j : ℤ) * S m := by
    have h1 : (m : ℤ) * S (r + j) - ((r + j : ℕ) : ℤ) * S m ≤ (m : ℤ) * S r - (r : ℤ) * S m := hle
    push_cast at h1
    linarith
  have : ((m * ∑ i ∈ range j, a (r + i) : ℕ) : ℤ) ≤ ((j * ∑ i ∈ range m, a i : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hsum, hT]
    exact key
  exact Int.ofNat_le.1 this

theorem sum_zmod_eq_sum_range {m : ℕ} [NeZero m] (f : ZMod m → ℕ) :
    ∑ x : ZMod m, f x = ∑ i ∈ range m, f (i : ZMod m) := by
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => ((i : ℕ) : ZMod m))
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hi),
      Nat.mod_eq_of_lt (Finset.mem_range.1 hj)] at h1
    exact h1
  · intro x _
    exact ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro i _
    rfl

/-- **C25-R4 (P12), cycle lemma.**  For `a : ℤ_m → ℕ` there is a rotation `r` such that every
`j ≤ m` consecutive terms from `r` sum to at most `j/m` of the total. -/
theorem cycle_lemma {m : ℕ} [NeZero m] (a : ZMod m → ℕ) :
    ∃ r : ZMod m, ∀ j, j ≤ m →
      m * ∑ i ∈ range j, a (r + (i : ZMod m)) ≤ j * ∑ x, a x := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hper : ∀ i : ℕ, a (((i + m : ℕ)) : ZMod m) = a ((i : ℕ) : ZMod m) := by
    intro i
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨r, -, hr⟩ := cycle_lemma_periodic hm (fun i => a (i : ZMod m)) hper
  refine ⟨(r : ZMod m), ?_⟩
  intro j hj
  have h := hr j hj
  rw [sum_zmod_eq_sum_range]
  have e : ∑ i ∈ range j, a ((r : ZMod m) + (i : ZMod m)) =
      ∑ i ∈ range j, a (((r + i : ℕ)) : ZMod m) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_add]
  rw [e]
  exact h

/-- **C25-R4, as the program uses it.**  If the total is at most `δ W / 2` (`C25-R3`), the
rotation of the cycle lemma has at most `⌊δ W j / (2 m)⌋` occupied rows among its first `j`,
for every `j ≤ m`: the prefix caps of `prefix.cpp`. -/
theorem prefix_caps_of_rotation {m : ℕ} [NeZero m] (a : ZMod m → ℕ) (δ W : ℕ)
    (hT : 2 * ∑ x, a x ≤ δ * W) :
    ∃ r : ZMod m, ∀ j, j ≤ m →
      ∑ i ∈ range j, a (r + (i : ZMod m)) ≤ δ * W * j / (2 * m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨r, hr⟩ := cycle_lemma a
  refine ⟨r, ?_⟩
  intro j hj
  have h := hr j hj
  rw [Nat.le_div_iff_mul_le (by omega)]
  nlinarith [h, hT, Nat.zero_le j]

/-! ### C25-R5 (a): shortening a spanning set at one coordinate -/

/-- **C25-R5 (a) (P14), one step of `intersect_zero`.**  Let `p ∈ B` have `p q = 1`.  Remove `p`
and add it to every other vector of `B` that is `1` at `q`: the result spans the part of
`span B` that vanishes at `q`. -/
theorem span_shorten_step (B : Set (Q → ZMod 2)) (p : Q → ZMod 2) (q : Q) (hp : p ∈ B)
    (hpq : p q = 1) (x : Q → ZMod 2) :
    x ∈ Submodule.span (ZMod 2) ((fun y => if y q = 0 then y else y + p) '' (B \ {p})) ↔
      x ∈ Submodule.span (ZMod 2) B ∧ x q = 0 := by
  set f : (Q → ZMod 2) → (Q → ZMod 2) := fun y => if y q = 0 then y else y + p with hf
  have hfq : ∀ y, f y q = 0 := by
    intro y
    by_cases hy : y q = 0
    · rw [hf]
      simp only [ite_eq_left hy]
      exact hy
    · rw [hf]
      simp only [ite_eq_right hy]
      show y q + p q = 0
      rw [zmod2_ne_zero.1 hy, hpq]
      decide
  have hfB : ∀ y ∈ B, f y ∈ Submodule.span (ZMod 2) B := by
    intro y hy
    by_cases hyq : y q = 0
    · rw [hf]
      simp only [ite_eq_left hyq]
      exact Submodule.subset_span hy
    · rw [hf]
      simp only [ite_eq_right hyq]
      exact Submodule.add_mem _ (Submodule.subset_span hy) (Submodule.subset_span hp)
  constructor
  · intro hx
    constructor
    · refine Submodule.span_le.2 ?_ hx
      rintro _ ⟨y, hy, rfl⟩
      exact hfB y hy.1
    · -- the vectors vanishing at `q` form a submodule
      have hle : Submodule.span (ZMod 2) (f '' (B \ {p})) ≤
          LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Q => ZMod 2) q) := by
        apply Submodule.span_le.2
        rintro _ ⟨y, -, rfl⟩
        exact hfq y
      exact hle hx
  · rintro ⟨hx, hxq⟩
    -- `B` lies in the span of `p` and the new vectors
    have hB : Submodule.span (ZMod 2) B ≤
        Submodule.span (ZMod 2) (insert p (f '' (B \ {p}))) := by
      apply Submodule.span_le.2
      intro y hy
      by_cases hyp : y = p
      · rw [hyp]
        exact Submodule.subset_span (Set.mem_insert _ _)
      · have hfy : f y ∈ Submodule.span (ZMod 2) (insert p (f '' (B \ {p}))) :=
          Submodule.subset_span (Set.mem_insert_of_mem _ ⟨y, ⟨hy, hyp⟩, rfl⟩)
        by_cases hyq : y q = 0
        · have : f y = y := by
            rw [hf]
            simp only [ite_eq_left hyq]
          rw [← this]
          exact hfy
        · have : f y = y + p := by
            rw [hf]
            simp only [ite_eq_right hyq]
          have hy' : y = f y + p := by
            rw [this]
            funext t
            show y t = y t + p t + p t
            rw [add_assoc, zmod2_add_self, add_zero]
          rw [hy']
          exact Submodule.add_mem _ hfy (Submodule.subset_span (Set.mem_insert _ _))
    obtain ⟨c, y, hy, hxy⟩ := Submodule.mem_span_insert.1 (hB hx)
    have hyq : y q = 0 := by
      have hle : Submodule.span (ZMod 2) (f '' (B \ {p})) ≤
          LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Q => ZMod 2) q) := by
        apply Submodule.span_le.2
        rintro _ ⟨z, -, rfl⟩
        exact hfq z
      exact hle hy
    have hc : c = 0 := by
      have h1 : x q = c * p q + y q := by
        rw [hxy]
        rfl
      rw [hxq, hpq, hyq, mul_one, add_zero] at h1
      exact h1.symm
    rw [hxy, hc, zero_smul, zero_add]
    exact hy

/-- **C25-R5 (a), the case "not changed".**  If no spanning vector is `1` at `q`, the whole span
vanishes at `q` (the row is already empty on the subspace). -/
theorem vanishes_of_no_pivot (B : Set (Q → ZMod 2)) (q : Q) (h : ∀ y ∈ B, y q = 0)
    {x : Q → ZMod 2} (hx : x ∈ Submodule.span (ZMod 2) B) : x q = 0 := by
  have hle : Submodule.span (ZMod 2) B ≤
      LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Q => ZMod 2) q) := by
    apply Submodule.span_le.2
    intro y hy
    exact h y hy
  exact hle hx

/-! ### C25-R8: averaging over rotations -/

/-- **C25-R8 (P13), for any finite abelian group.**  Some translate of the window `Wd` carries at
most its share of the total. -/
theorem exists_translate_le_avg {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : G → ℕ) (Wd : Finset G) :
    ∃ r : G, Fintype.card G * ∑ i ∈ Wd, a (r + i) ≤ Wd.card * ∑ x, a x := by
  have hsum : ∑ r : G, Fintype.card G * ∑ i ∈ Wd, a (r + i) =
      ∑ _r : G, Wd.card * ∑ x, a x := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ i ∈ Wd, ∑ r : G, a (r + i) = ∑ x, a x := by
      intro i _
      exact Equiv.sum_comp (Equiv.addRight i) a
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, smul_eq_mul]
  obtain ⟨r, -, hr⟩ := Finset.exists_le_of_sum_le
    (s := (univ : Finset G)) ⟨0, Finset.mem_univ _⟩ (le_of_eq hsum)
  exact ⟨r, hr⟩

/-- **C25-R8 (P13)** for `ℤ_m`. -/
theorem exists_rotation_le {m : ℕ} [NeZero m] (a : ZMod m → ℕ) (Wd : Finset (ZMod m)) :
    ∃ r : ZMod m, m * ∑ i ∈ Wd, a (r + i) ≤ Wd.card * ∑ x, a x := by
  obtain ⟨r, hr⟩ := exists_translate_le_avg a Wd
  rw [ZMod.card] at hr
  exact ⟨r, hr⟩

/-- **C25-R8, as the program uses it.**  With `a x ∈ {0, 1}` the indicator of "row `x` is
occupied": some rotation has at most `⌊w T / m⌋` occupied rows in a window of `w` rows. -/
theorem window_cap {m : ℕ} [NeZero m] (a : ZMod m → ℕ) (Wd : Finset (ZMod m)) :
    ∃ r : ZMod m, ∑ i ∈ Wd, a (r + i) ≤ Wd.card * (∑ x, a x) / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨r, hr⟩ := exists_rotation_le a Wd
  refine ⟨r, ?_⟩
  rw [Nat.le_div_iff_mul_le hm]
  rw [Nat.mul_comm]
  exact hr

end QEDVerify.Code25

namespace QEDVerify.Code23

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ### C23-R2: projected cost and layer separation -/

/-- **C23-R2 (b) (P15).**  `P₀`, `P₁`, `Y` pairwise disjoint and `s` inside their union: one of
the two projected costs `2 |s ∩ P_h| + |s ∩ Y|` is at most `|s|`. -/
theorem min_cost_le (s P₀ P₁ Y : Finset Q) (h01 : Disjoint P₀ P₁) (h0Y : Disjoint P₀ Y)
    (h1Y : Disjoint P₁ Y) (hs : s ⊆ P₀ ∪ P₁ ∪ Y) :
    min (2 * (s ∩ P₀).card + (s ∩ Y).card) (2 * (s ∩ P₁).card + (s ∩ Y).card) ≤ s.card := by
  have hsplit : s = (s ∩ P₀) ∪ (s ∩ P₁) ∪ (s ∩ Y) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hq
      have := hs hq
      simp only [Finset.mem_union] at this
      tauto
    · tauto
  have hd1 : Disjoint (s ∩ P₀) (s ∩ P₁) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right h01)
  have hd2 : Disjoint ((s ∩ P₀) ∪ (s ∩ P₁)) (s ∩ Y) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right h0Y),
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right h1Y)⟩
  have hcard : s.card = (s ∩ P₀).card + (s ∩ P₁).card + (s ∩ Y).card := by
    conv_lhs => rw [hsplit]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [hcard]
  rcases Nat.le_total (s ∩ P₀).card (s ∩ P₁).card with h | h
  · exact le_trans (min_le_left _ _) (by omega)
  · exact le_trans (min_le_right _ _) (by omega)

/-- The part of a word inside a set of qubits. -/
def restrict (A : Finset Q) (x : Q → ZMod 2) : Q → ZMod 2 := fun q => if q ∈ A then x q else 0

theorem parityOn_restrict {r A : Finset Q} (h : r ⊆ A) (x : Q → ZMod 2) :
    parityOn r (restrict A x) = parityOn r x := by
  unfold parityOn restrict
  apply Finset.sum_congr rfl
  intro q hq
  rw [ite_eq_left (h hq)]

/-- **C23-R2 (a) (P16).**  If the rows of layer `h` lie in `A_h = P_h ∪ Y`, a word has zero
syndrome iff its projection to `A_0` has zero syndrome on layer 0 and its projection to `A_1` on
layer 1. -/
theorem mem_kerOf_layers {ι₀ ι₁ : Type*} (r₀ : ι₀ → Finset Q) (r₁ : ι₁ → Finset Q)
    (A₀ A₁ : Finset Q) (h₀ : ∀ i, r₀ i ⊆ A₀) (h₁ : ∀ i, r₁ i ⊆ A₁) (v : Q → ZMod 2) :
    v ∈ kerOf (Sum.elim r₀ r₁) ↔ restrict A₀ v ∈ kerOf r₀ ∧ restrict A₁ v ∈ kerOf r₁ := by
  constructor
  · intro hv
    constructor
    · intro i
      rw [parityOn_restrict (h₀ i)]
      exact hv (Sum.inl i)
    · intro i
      rw [parityOn_restrict (h₁ i)]
      exact hv (Sum.inr i)
  · rintro ⟨hv0, hv1⟩ i
    cases i with
    | inl i =>
      have := hv0 i
      rw [parityOn_restrict (h₀ i)] at this
      exact this
    | inr i =>
      have := hv1 i
      rw [parityOn_restrict (h₁ i)] at this
      exact this

/-! ### C23-R3: pure words -/

/-- **C23-R3, first part.**  If no nonzero stabilizer is supported inside `P₀` (H4), every nonzero
zero-syndrome word inside `P₀` is a logical. -/
theorem isLogical_of_supp_subset {C : Sector Q} {P₀ : Finset Q}
    (hS : ∀ s ∈ C.S, supp s ⊆ P₀ → s = 0) {v : Q → ZMod 2} (hv : v ∈ C.K) (hne : v ≠ 0)
    (hsub : supp v ⊆ P₀) : C.IsLogical v :=
  ⟨hv, fun h => hne (hS v h hsub)⟩

/-- **C23-R3 (P17).**  Assume H4 and a permutation `σ` that moves `P₁` into `P₀` and maps
zero-syndrome words inside `P₁` to zero-syndrome words (H3: the two private layers are the same
incidence structure).  Then a nonzero zero-syndrome word of weight `w` inside `P₀` or inside
`P₁` gives a logical of weight `w` inside `P₀`. -/
theorem exists_logical_in_P0 {C : Sector Q} {P₀ P₁ : Finset Q} (σ : Equiv.Perm Q)
    (hS : ∀ s ∈ C.S, supp s ⊆ P₀ → s = 0) (hσP : ∀ q ∈ P₁, σ q ∈ P₀)
    (hσK : ∀ u ∈ C.K, supp u ⊆ P₁ → permute σ u ∈ C.K) {v : Q → ZMod 2} (hv : v ∈ C.K)
    (hne : v ≠ 0) (hsub : supp v ⊆ P₀ ∨ supp v ⊆ P₁) :
    ∃ v', C.IsLogical v' ∧ supp v' ⊆ P₀ ∧ wt v' = wt v := by
  rcases hsub with h | h
  · exact ⟨v, isLogical_of_supp_subset hS hv hne h, h, rfl⟩
  · refine ⟨permute σ v, isLogical_of_supp_subset hS (hσK v hv h) ?_ ?_, ?_, wt_permute σ v⟩
    · intro h0
      apply hne
      have h1 := congrArg (permute σ.symm) h0
      rw [permute_symm_permute] at h1
      rw [h1]
      funext q
      rfl
    · intro q hq
      rw [supp_permute, Finset.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact hσP q' (h hq')
    · intro q hq
      rw [supp_permute, Finset.mem_map] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact hσP q' (h hq')

/-! ### C23-R6, C23-R7: counting and price bounds -/

/-- **C23-R6.**  If every qubit lies on at most three rows and a set `X` of qubits meets every
row of `O`, then `|O| ≤ 3 |X|`. -/
theorem card_odd_le_three_mul {ι : Type*} [DecidableEq ι] (rows : ι → Finset Q) (O : Finset ι)
    (X : Finset Q) (hdeg : ∀ q ∈ X, (O.filter fun r => q ∈ rows r).card ≤ 3)
    (hmeet : ∀ r ∈ O, (X ∩ rows r).Nonempty) : O.card ≤ 3 * X.card := by
  have hsub : O ⊆ X.biUnion fun q => O.filter fun r => q ∈ rows r := by
    intro r hr
    obtain ⟨q, hq⟩ := hmeet r hr
    rw [Finset.mem_biUnion]
    exact ⟨q, (Finset.mem_inter.1 hq).1, Finset.mem_filter.2 ⟨hr, (Finset.mem_inter.1 hq).2⟩⟩
  calc O.card ≤ (X.biUnion fun q => O.filter fun r => q ∈ rows r).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ X, (O.filter fun r => q ∈ rows r).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ X, 3 := Finset.sum_le_sum hdeg
    _ = 3 * X.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- **C23-R7 (P19), price bound.**  `O` a set of rows, `X` a set of available qubits meeting
every row of `O`, `c q` the cost of a qubit, `h q` the number of rows of `O` through `q`.  If
`π r ≤ c q / h q` for every available qubit `q` of row `r`, then `Σ_{r ∈ O} π r ≤ cost(X)`. -/
theorem price_bound {ι : Type*} [DecidableEq ι] (rows : ι → Finset Q) (O : Finset ι)
    (Av X : Finset Q) (c : Q → ℕ) (π : ι → ℚ)
    (hπ : ∀ r ∈ O, ∀ q ∈ Av ∩ rows r,
      π r ≤ (c q : ℚ) / ((O.filter fun r' => q ∈ rows r').card : ℚ))
    (hX : X ⊆ Av) (hmeet : ∀ r ∈ O, (X ∩ rows r).Nonempty) :
    ∑ r ∈ O, π r ≤ ∑ q ∈ X, (c q : ℚ) := by
  classical
  rcases O.eq_empty_or_nonempty with hO | ⟨r0, hr0⟩
  · rw [hO, Finset.sum_empty]
    exact Finset.sum_nonneg (fun q _ => Nat.cast_nonneg _)
  -- a qubit of `X` on each row of `O`
  let pick : ι → Q := fun r => if h : r ∈ O then (hmeet r h).choose else (hmeet r0 hr0).choose
  have hpick : ∀ r ∈ O, pick r ∈ X ∧ pick r ∈ rows r := by
    intro r hr
    have h1 : pick r = (hmeet r hr).choose := dite_eq_left hr
    have h2 := (hmeet r hr).choose_spec
    rw [← h1] at h2
    exact Finset.mem_inter.1 h2
  have h1 : ∑ r ∈ O, π r ≤
      ∑ r ∈ O, (c (pick r) : ℚ) / ((O.filter fun r' => pick r ∈ rows r').card : ℚ) := by
    apply Finset.sum_le_sum
    intro r hr
    exact hπ r hr (pick r) (Finset.mem_inter.2 ⟨hX (hpick r hr).1, (hpick r hr).2⟩)
  have h2 : ∑ r ∈ O, (c (pick r) : ℚ) / ((O.filter fun r' => pick r ∈ rows r').card : ℚ) =
      ∑ q ∈ X, ∑ r ∈ O.filter (fun r => pick r = q),
        (c (pick r) : ℚ) / ((O.filter fun r' => pick r ∈ rows r').card : ℚ) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun r hr => (hpick r hr).1) _
  have h3 : ∀ q ∈ X, ∑ r ∈ O.filter (fun r => pick r = q),
      (c (pick r) : ℚ) / ((O.filter fun r' => pick r ∈ rows r').card : ℚ) ≤ (c q : ℚ) := by
    intro q _
    have e : ∑ r ∈ O.filter (fun r => pick r = q),
        (c (pick r) : ℚ) / ((O.filter fun r' => pick r ∈ rows r').card : ℚ) =
        ((O.filter fun r => pick r = q).card : ℚ) *
          ((c q : ℚ) / ((O.filter fun r' => q ∈ rows r').card : ℚ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro r hr
      rw [(Finset.mem_filter.1 hr).2]
    rw [e]
    have hle : (O.filter fun r => pick r = q).card ≤ (O.filter fun r' => q ∈ rows r').card := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrO, hrq⟩ := Finset.mem_filter.1 hr
      refine Finset.mem_filter.2 ⟨hrO, ?_⟩
      rw [← hrq]
      exact (hpick r hrO).2
    have hc : (0 : ℚ) ≤ (c q : ℚ) := Nat.cast_nonneg _
    by_cases h0 : (O.filter fun r' => q ∈ rows r').card = 0
    · have : (O.filter fun r => pick r = q).card = 0 := Nat.le_zero.1 (h0 ▸ hle)
      rw [this, Nat.cast_zero, zero_mul]
      exact hc
    · have hpos : (0 : ℚ) < ((O.filter fun r' => q ∈ rows r').card : ℚ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
      have hle' : ((O.filter fun r => pick r = q).card : ℚ) ≤
          ((O.filter fun r' => q ∈ rows r').card : ℚ) := Nat.cast_le.2 hle
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith [hle', hc]
  calc ∑ r ∈ O, π r ≤ _ := h1
    _ = _ := h2
    _ ≤ ∑ q ∈ X, (c q : ℚ) := Finset.sum_le_sum h3

/-! ### C23-R9: disjoint minimal pieces -/

/-- A minimal piece of a subspace `K`: a nonzero element with no nonzero element of `K` properly
inside its support. -/
def IsMinimalPiece (K : Submodule (ZMod 2) (Q → ZMod 2)) (t : Q → ZMod 2) : Prop :=
  t ∈ K ∧ t ≠ 0 ∧ ∀ w ∈ K, w ≠ 0 → supp w ⊆ supp t → w = t

/-- A nonzero element of `K` contains a minimal piece. -/
theorem exists_minimalPiece_le (K : Submodule (ZMod 2) (Q → ZMod 2)) {u : Q → ZMod 2}
    (hu : u ∈ K) (hne : u ≠ 0) : ∃ t, IsMinimalPiece K t ∧ supp t ⊆ supp u := by
  classical
  -- among the nonzero elements of `K` inside `supp u`, one of least weight
  let cand : Finset (Q → ZMod 2) :=
    univ.filter fun t => t ∈ K ∧ t ≠ 0 ∧ supp t ⊆ supp u
  have hcand : cand.Nonempty :=
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hne, Finset.Subset.refl _⟩⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image cand wt hcand
  obtain ⟨-, htK, htne, htsub⟩ := Finset.mem_filter.1 ht
  refine ⟨t, ⟨htK, htne, ?_⟩, htsub⟩
  intro w hwK hwne hwsub
  have hwc : w ∈ cand :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hwK, hwne, hwsub.trans htsub⟩
  have h1 : wt t ≤ wt w := hmin w hwc
  have h2 : supp w = supp t := Finset.eq_of_subset_of_card_le hwsub h1
  exact eq_of_supp_eq h2

/-- **C23-R9 (a) (P18).**  Every element of a subspace `K` is the sum of minimal pieces of `K`
with pairwise disjoint supports inside its support. -/
theorem exists_minimal_decomposition (K : Submodule (ZMod 2) (Q → ZMod 2)) :
    ∀ (n : ℕ) (u : Q → ZMod 2), u ∈ K → wt u ≤ n →
      ∃ ps : Finset (Q → ZMod 2), (∀ t ∈ ps, IsMinimalPiece K t ∧ supp t ⊆ supp u) ∧
        (∀ t ∈ ps, ∀ t' ∈ ps, t ≠ t' → Disjoint (supp t) (supp t')) ∧ ∑ t ∈ ps, t = u := by
  classical
  intro n
  induction n with
  | zero =>
    intro u _ hwt
    have hu0 : u = 0 := eq_zero_of_wt_eq_zero (Nat.le_zero.1 hwt)
    refine ⟨∅, fun t ht => absurd ht (Finset.notMem_empty t),
      fun t ht => absurd ht (Finset.notMem_empty t), ?_⟩
    rw [Finset.sum_empty, hu0]
  | succ n ih =>
    intro u hu hwt
    by_cases hne : u = 0
    · refine ⟨∅, fun t ht => absurd ht (Finset.notMem_empty t),
        fun t ht => absurd ht (Finset.notMem_empty t), ?_⟩
      rw [Finset.sum_empty, hne]
    · obtain ⟨t, htmin, htsub⟩ := exists_minimalPiece_le K hu hne
      have hwt' := wt_add_of_supp_subset htsub
      have htpos : 0 < wt t := by
        rcases Nat.eq_zero_or_pos (wt t) with h | h
        · exact absurd (eq_zero_of_wt_eq_zero h) htmin.2.1
        · exact h
      have hu' : u + t ∈ K := K.add_mem hu htmin.1
      obtain ⟨ps, hps, hdis, hsum⟩ := ih (u + t) hu' (by omega)
      -- the support of `u + t` is `supp u` without `supp t`
      have hsupp : ∀ q, q ∈ supp (u + t) → q ∈ supp u ∧ q ∉ supp t := by
        intro q hq
        rcases mem_supp_add.1 hq with h | h
        · exact h
        · exact absurd (htsub h.2) h.1
      have htnot : t ∉ ps := by
        intro htps
        obtain ⟨q, hq⟩ : (supp t).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          exact htmin.2.1 (eq_zero_of_supp_eq_empty h)
        exact (hsupp q ((hps t htps).2 hq)).2 hq
      refine ⟨insert t ps, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]
          exact ⟨htmin, htsub⟩
        · exact ⟨(hps p h).1, fun q hq => (hsupp q ((hps p h).2 hq)).1⟩
      · intro p hp p' hp' hpp'
        rcases Finset.mem_insert.1 hp with h | h <;> rcases Finset.mem_insert.1 hp' with h' | h'
        · exact absurd (h.trans h'.symm) hpp'
        · rw [h, Finset.disjoint_left]
          intro q hq hq'
          exact (hsupp q ((hps p' h').2 hq')).2 hq
        · rw [h', Finset.disjoint_right]
          intro q hq hq'
          exact (hsupp q ((hps p h).2 hq')).2 hq
        · exact hdis p h p' h' hpp'
      · rw [Finset.sum_insert htnot, hsum]
        funext q
        show t q + (u q + t q) = u q
        rw [add_comm (u q), ← add_assoc, zmod2_add_self, zero_add]

/-- **C23-R9 (b).**  Let `v` be a minimum-weight logical and `t` a nonzero zero-syndrome word
inside `supp v` that misses some qubit of `v` (for instance a piece of a projection of `v` without
shared qubit, completed by zero).  This is impossible: so every such piece is all of `v`. -/
theorem no_private_piece {C : Sector Q} {v t : Q → ZMod 2} (hv : C.IsMinLogical v)
    (ht : t ∈ C.K) (hsub : supp t ⊆ supp v) (hne : t ≠ 0) : t = v := by
  rcases hv.eq_zero_or_eq_of_supp_subset ht hsub with h | h
  · exact absurd h hne
  · exact h

end QEDVerify.Code23

/-! ## Axiom audit -/

#print axioms QEDVerify.Code25.parityOn_eq_card
#print axioms QEDVerify.Code25.even_inter_of_mem_kerOf
#print axioms QEDVerify.Code25.two_mul_occupied_le
#print axioms QEDVerify.Code25.cycle_lemma_periodic
#print axioms QEDVerify.Code25.sum_zmod_eq_sum_range
#print axioms QEDVerify.Code25.cycle_lemma
#print axioms QEDVerify.Code25.prefix_caps_of_rotation
#print axioms QEDVerify.Code25.span_shorten_step
#print axioms QEDVerify.Code25.vanishes_of_no_pivot
#print axioms QEDVerify.Code25.exists_translate_le_avg
#print axioms QEDVerify.Code25.exists_rotation_le
#print axioms QEDVerify.Code25.window_cap
#print axioms QEDVerify.Code23.min_cost_le
#print axioms QEDVerify.Code23.parityOn_restrict
#print axioms QEDVerify.Code23.mem_kerOf_layers
#print axioms QEDVerify.Code23.isLogical_of_supp_subset
#print axioms QEDVerify.Code23.exists_logical_in_P0
#print axioms QEDVerify.Code23.card_odd_le_three_mul
#print axioms QEDVerify.Code23.price_bound
#print axioms QEDVerify.Code23.exists_minimalPiece_le
#print axioms QEDVerify.Code23.exists_minimal_decomposition
#print axioms QEDVerify.Code23.no_private_piece
