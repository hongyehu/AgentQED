/-
Rules of the code21 affine-flat search (`memory/entries/0025_code21/tools/flat_search.cpp`,
`covered.cpp`, `lowcoset.cpp`, `fused.cpp`, `flats.py`, `verify_fast.cpp`, `flat_proof.md`;
rule catalogue `verification/rules/BY_CODE.md`, rule IDs `C21-R1 … C21-R16`).

Everything in this file is proved (no `sorry`, no axioms beyond Lean's three standard ones; see
the `#print axioms` block at the end).  Rules that are theorems of the shared library or of
`QEDVerify.Code06` are not repeated. See `verification/rules/RULES.md` for the corresponding
theorems.

Setting.  `Q` is the set of qubits; `prim : τ → Finset Q` are the rows of the primary class
(class 0), which partition `Q`; a zero-syndrome support `L` meets every primary row evenly.

Contents.
* C21-R6, C21-R14  events: `IsEventPairing`, `exists_isEventPairing`, `two_mul_card_eventsIn`,
                   `card_eventsIn_le_one_iff`, `sum_card_inter_prim`, `events_eq_or_disjoint`;
* C21-R4           `card_inter_shift`, `evMult_shift`, `pattern_shift`;
* C21-R9           `cover_of_exact`, `cover_of_halves`, `cover_of_verifier`, `pair_group_cover`;
* C21-R10, C21-R11 `rho_eq_zero_iff`, `solutions_eq`, `exact_matching`;
* C21-R12, C21-R13 `frozen_coord`, `frozen_weight_le`, `frozen_row_le_two`;
* C21-R7           the evaluation-code lemma `evaluation_code_lemma` (patterns `FlatPattern`),
                   with the code-level steps `sphere_packing`, `perfect_of_sphere`,
                   `triple_of_perfect`, `sep_of_perfect`, `hasTriple_of_card`,
                   `surj_of_no_triple`, `exists_pair_avoiding`, `sep_of_no_triple`,
                   `exists_word_shape`;
* section C.3      `flat_cover_complete`: every zero-syndrome support of weight at most 30
                   has one of the seven shapes of the table of C.3 (C21-R6 with C21-R7).
-/
import QEDVerify
import QEDVerify.Code06

set_option linter.unusedSectionVars false

namespace QEDVerify.Code21

open Finset Code06

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {τ : Type*}

/-! ### C21-R6, C21-R14: events -/

/-- A pairing of `L` inside the rows of the primary class: `π` is an involution of `L` without
fixed points that keeps every qubit on its primary row.  The *events* are the pairs
`{q, π q}`. -/
structure IsEventPairing (prim : τ → Finset Q) (L : Finset Q) (π : Q → Q) : Prop where
  mem : ∀ q ∈ L, π q ∈ L
  ne : ∀ q ∈ L, π q ≠ q
  invol : ∀ q ∈ L, π (π q) = q
  row : ∀ q ∈ L, ∀ t, q ∈ prim t → π q ∈ prim t

/-- **C21-R6 (a pairing exists).**  If the primary rows partition the qubits and `L` meets
each of them evenly, `L` can be split into events. -/
theorem exists_isEventPairing (prim : τ → Finset Q) (hpart : ∀ q, ∃! t, q ∈ prim t)
    (L : Finset Q) (hL : ∀ t, Even (L ∩ prim t).card) : ∃ π, IsEventPairing prim L π := by
  obtain ⟨π', hπ'⟩ := exists_isPairing prim L hL
  have hpart' : ∀ q, ∃ t, q ∈ prim t ∧ ∀ y, q ∈ prim y → y = t := hpart
  choose rowOf hrow huniq using hpart'
  refine ⟨fun q => π' (rowOf q) q, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    exact (hπ'.mem (rowOf q) q hq (hrow q)).1
  · intro q hq
    exact hπ'.ne (rowOf q) q hq (hrow q)
  · intro q hq
    have h1 := (hπ'.mem (rowOf q) q hq (hrow q)).2
    have h2 : rowOf (π' (rowOf q) q) = rowOf q := (huniq _ _ h1).symm
    show π' (rowOf (π' (rowOf q) q)) (π' (rowOf q) q) = q
    rw [h2]
    exact hπ'.invol (rowOf q) q hq (hrow q)
  · intro q hq t hqt
    have h2 : t = rowOf q := huniq q t hqt
    rw [h2]
    exact (hπ'.mem (rowOf q) q hq (hrow q)).2

/-- The events of the pairing `π` in the primary row `t`. -/
def eventsIn (prim : τ → Finset Q) (L : Finset Q) (π : Q → Q) (t : τ) : Finset (Finset Q) :=
  (L ∩ prim t).image fun q => {q, π q}

/-- **C21-R6 (`Λ(L)` does not depend on the pairing).**  Whatever the pairing, the row `t`
carries `|L ∩ row t| / 2` events: the label of row `t` has multiplicity `|L ∩ row t| / 2` in
the multiset of event labels. -/
theorem two_mul_card_eventsIn {prim : τ → Finset Q} {L : Finset Q} {π : Q → Q}
    (hπ : IsEventPairing prim L π) (t : τ) :
    2 * (eventsIn prim L π t).card = (L ∩ prim t).card := by
  unfold eventsIn
  rw [Finset.card_eq_sum_card_image (fun q => ({q, π q} : Finset Q)) (L ∩ prim t)]
  have hfib : ∀ b ∈ (L ∩ prim t).image (fun q => ({q, π q} : Finset Q)),
      ((L ∩ prim t).filter fun a => ({a, π a} : Finset Q) = b).card = 2 := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hqL, hqt⟩ := Finset.mem_inter.1 hq
    have h1 : ((L ∩ prim t).filter fun a => ({a, π a} : Finset Q) = {q, π q}) = {q, π q} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        have h3 : a ∈ ({a, π a} : Finset Q) := Finset.mem_insert_self _ _
        rw [h] at h3
        simpa using h3
      · intro ha
        rcases ha with ha | ha
        · rw [ha]
          exact ⟨hq, rfl⟩
        · rw [ha]
          refine ⟨Finset.mem_inter.2 ⟨hπ.mem q hqL, hπ.row q hqL t hqt⟩, ?_⟩
          rw [hπ.invol q hqL, Finset.pair_comm]
    rw [h1, Finset.card_pair_eq_two_iff.2 (hπ.ne q hqL).symm]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **C21-R6 ("all labels distinct").**  The label of row `t` occurs at most once among the
events iff the row has at most two qubits of `L`. -/
theorem card_eventsIn_le_one_iff {prim : τ → Finset Q} {L : Finset Q} {π : Q → Q}
    (hπ : IsEventPairing prim L π) (t : τ) :
    (eventsIn prim L π t).card ≤ 1 ↔ (L ∩ prim t).card ≤ 2 := by
  have h := two_mul_card_eventsIn hπ t
  omega

/-- **C21-R6 (number of events).**  The primary rows partition the qubits, so the sizes
`|L ∩ row t|` add up to `|L|`: a support of weight `2k` has `k` events. -/
theorem sum_card_inter_prim [Fintype τ] [DecidableEq τ] (prim : τ → Finset Q)
    (hpart : ∀ q, ∃! t, q ∈ prim t) (L : Finset Q) : ∑ t, (L ∩ prim t).card = L.card := by
  have hpart' : ∀ q, ∃ t, q ∈ prim t ∧ ∀ y, q ∈ prim y → y = t := hpart
  choose rowOf hrow huniq using hpart'
  rw [Finset.card_eq_sum_card_fiberwise (f := rowOf) (s := L) (t := univ)
    (by intro a _; simp)]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ext q
  simp only [Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hqt⟩
    exact ⟨hq, (huniq q t hqt).symm⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨hq, hrow q⟩

/-- **C21-R14.**  Two events of one pairing are equal or disjoint: tuples of events with a
common qubit need not be considered (`fused.cpp:87-89`, `:105`, `:115`, `:237`). -/
theorem events_eq_or_disjoint {prim : τ → Finset Q} {L : Finset Q} {π : Q → Q}
    (hπ : IsEventPairing prim L π) {q q' : Q} (hq : q ∈ L) (hq' : q' ∈ L) :
    ({q, π q} : Finset Q) = {q', π q'} ∨ Disjoint ({q, π q} : Finset Q) {q', π q'} := by
  by_cases h : Disjoint ({q, π q} : Finset Q) {q', π q'}
  · exact Or.inr h
  · left
    rw [Finset.not_disjoint_iff] at h
    obtain ⟨z, hz1, hz2⟩ := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have key : q = q' ∨ q = π q' := by
      rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · exact Or.inr (h1.symm.trans h2)
      · right
        rw [← hπ.invol q hq, ← h1, h2]
      · left
        rw [← hπ.invol q hq, ← h1, h2, hπ.invol q' hq']
    rcases key with h | h
    · rw [h]
    · rw [h, hπ.invol q' hq', Finset.pair_comm]

/-! ### C21-R4: the shift acts on the row labels -/

/-- The multiplicity of the label of row `t` in `Λ(L)`. -/
def evMult (prim : τ → Finset Q) (L : Finset Q) (t : τ) : ℕ := (L ∩ prim t).card / 2

/-- **C21-R4.**  If `σ` maps row `t` onto row `s t` (G2: `s t = t + 1`), the translate `σ(L)`
has on row `s t` as many qubits as `L` has on row `t`. -/
theorem card_inter_shift {prim : τ → Finset Q} {σ : Equiv.Perm Q} {s : τ → τ}
    (hσ : ∀ q t, σ q ∈ prim (s t) ↔ q ∈ prim t) (L : Finset Q) (t : τ) :
    ((L.map σ.toEmbedding) ∩ prim (s t)).card = (L ∩ prim t).card := by
  have h : (L.map σ.toEmbedding) ∩ prim (s t) = (L ∩ prim t).map σ.toEmbedding := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_map_equiv]
    have h1 := hσ (σ.symm q) t
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
  rw [h, Finset.card_map]

/-- **C21-R4 (`Λ(σ(L)) = x · Λ(L)`).**  The multiplicity of row `s t` in `Λ(σ(L))` is that of
row `t` in `Λ(L)`; with `λ(s t) = x · λ(t)` this is multiplication of the labels by `x`. -/
theorem evMult_shift {prim : τ → Finset Q} {σ : Equiv.Perm Q} {s : τ → τ}
    (hσ : ∀ q t, σ q ∈ prim (s t) ↔ q ∈ prim t) (L : Finset Q) (t : τ) :
    evMult prim (L.map σ.toEmbedding) (s t) = evMult prim L t := by
  unfold evMult
  rw [card_inter_shift hσ]

/-- **C21-R4 / C21-R8 (the coset pattern moves with the support).**  Let the labels satisfy
`λ(s t) = X (λ t)` with `X` invertible.  For any function `f` on labels (an affine function,
or the pair `(f₁, f₂)`), the function `f ∘ X⁻¹` takes on row `s t` the value `f` takes on row
`t`: the events of `σ(L)` have with respect to `(f₁ ∘ X⁻¹, f₂ ∘ X⁻¹)` the coset pattern the
events of `L` have with respect to `(f₁, f₂)`. -/
theorem pattern_shift {Λ β : Type*} (lam : τ → Λ) (s : τ → τ) (X : Equiv.Perm Λ)
    (hlam : ∀ t, lam (s t) = X (lam t)) (f : Λ → β) (t : τ) :
    (f ∘ X.symm) (lam (s t)) = f (lam t) := by
  simp [hlam]

/-! ### C21-R9: cover tables -/

/-- **C21-R9 (a), first step of `verify_fast.cpp`.**  If every subset of `{0, …, N-1}` of size
exactly `min N t` lies in a block, every subset of size at most `t` does. -/
theorem cover_of_exact {N t : ℕ} {blocks : Finset (Finset ℕ)}
    (h : ∀ T ⊆ range N, T.card = min N t → ∃ B ∈ blocks, T ⊆ B) :
    ∀ T ⊆ range N, T.card ≤ t → ∃ B ∈ blocks, T ⊆ B := by
  intro T hT hcard
  have h1 : T.card ≤ N := by
    have h2 := Finset.card_le_card hT
    rwa [Finset.card_range] at h2
  obtain ⟨T', hTT', hT'N, hT'card⟩ := Finset.exists_subsuperset_card_eq hT (n := min N t)
    (le_min h1 hcard) (by rw [Finset.card_range]; exact min_le_left _ _)
  obtain ⟨B, hB, hTB⟩ := h T' hT'N hT'card
  exact ⟨B, hB, hTT'.trans hTB⟩

/-- **C21-R9 (a), second step of `verify_fast.cpp`.**  The ground set is split into a left
half `{0, …, a-1}` and a right half `{a, …, N-1}`.  If for every `k ≤ m`, every left part of
size `m - k` and every right part of size `k` some block contains both, every subset of size
`m` lies in a block. -/
theorem cover_of_halves {N a m : ℕ} {blocks : Finset (Finset ℕ)}
    (h : ∀ k ≤ m, ∀ l ⊆ range a, l.card = m - k →
      ∀ r ⊆ (range N).filter (fun i => ¬ i < a), r.card = k → ∃ B ∈ blocks, l ∪ r ⊆ B) :
    ∀ T ⊆ range N, T.card = m → ∃ B ∈ blocks, T ⊆ B := by
  intro T hT hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun i => i < a)
  have hunion := Finset.filter_union_filter_not_eq (p := fun i => i < a) T
  obtain ⟨B, hB, hsub⟩ := h (T.filter fun i => ¬ i < a).card (by omega)
    (T.filter fun i => i < a)
    (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) (by omega)
    (T.filter fun i => ¬ i < a)
    (fun i hi => Finset.mem_filter.2 ⟨hT (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩)
    rfl
  rw [hunion] at hsub
  exact ⟨B, hB, hsub⟩

/-- **C21-R9 (a): what `verify_fast.cpp` establishes.**  If the test of the verifier passes
for a ground set of size `N` (every left part of size `min N t - k` and right part of size
`k` lie together in a block), then every subset of size at most `t` lies in a block.  That the
bit operations of `verify_fast.cpp:27-37` perform this test is a statement about the code. -/
theorem cover_of_verifier {N a t : ℕ} {blocks : Finset (Finset ℕ)}
    (h : ∀ k ≤ min N t, ∀ l ⊆ range a, l.card = min N t - k →
      ∀ r ⊆ (range N).filter (fun i => ¬ i < a), r.card = k → ∃ B ∈ blocks, l ∪ r ⊆ B) :
    ∀ T ⊆ range N, T.card ≤ t → ∃ B ∈ blocks, T ⊆ B :=
  cover_of_exact (cover_of_halves h)

/-- **C21-R9 (b): the pair-group cover of `flat_search.cpp:118-131`.**  The `N` rows of a main
flat are grouped in consecutive pairs (`⌈N/2⌉` groups; row `i` is in group `⌊i/2⌋`), and the
blocks are the unions of `k` groups, for all choices of `k` groups (`k < ⌈N/2⌉` is checked at
line 129).  Every set of at most `k` rows lies in one block. -/
theorem pair_group_cover {N k : ℕ} (hk : k ≤ (N + 1) / 2) :
    ∀ T ⊆ range N, T.card ≤ k → ∃ S ⊆ range ((N + 1) / 2), S.card = k ∧
      T ⊆ (range N).filter (fun i => i / 2 ∈ S) := by
  intro T hT hcard
  have h1 : T.image (fun i => i / 2) ⊆ range ((N + 1) / 2) := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    have h2 := Finset.mem_range.1 (hT hi)
    exact Finset.mem_range.2 (by omega)
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq h1 (n := k)
    (Finset.card_image_le.trans hcard) (by rw [Finset.card_range]; exact hk)
  exact ⟨S, hS2, hS3, fun i hi =>
    Finset.mem_filter.2 ⟨hT hi, hS1 (Finset.mem_image_of_mem _ hi)⟩⟩

/-! ### C21-R10, C21-R11: elimination inside a block and exact matching -/

section Elimination

variable {E Y S : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup Y]
  [Module (ZMod 2) Y] [AddCommGroup S] [Module (ZMod 2) S]

theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, zero_smul]

/-- **C21-R10 (c).**  Let `ρ` and `repr` be the output of the elimination for the linear map
`syn`: `syn (repr y) = y + ρ y` for all `y`, and `ρ` vanishes on the image of `syn`.  Then
`ρ y = 0` iff `y` is in the image of `syn`. -/
theorem rho_eq_zero_iff (syn : E →ₗ[ZMod 2] Y) (ρ : Y →ₗ[ZMod 2] Y) (repr : Y →ₗ[ZMod 2] E)
    (h1 : ∀ y, syn (repr y) = y + ρ y) (h2 : ∀ x, ρ (syn x) = 0) (y : Y) :
    ρ y = 0 ↔ y ∈ LinearMap.range syn := by
  constructor
  · intro h
    exact ⟨repr y, by rw [h1, h, add_zero]⟩
  · rintro ⟨x, rfl⟩
    exact h2 x

/-- **C21-R10 / C21-R11 (the solution set).**  If `ρ y = 0`, the solutions of `syn X = y` are
the coset `repr y + ker syn`. -/
theorem solutions_eq (syn : E →ₗ[ZMod 2] Y) (ρ : Y →ₗ[ZMod 2] Y) (repr : Y →ₗ[ZMod 2] E)
    (h1 : ∀ y, syn (repr y) = y + ρ y) {y : Y} (hy : ρ y = 0) (X : E) :
    syn X = y ↔ X + repr y ∈ LinearMap.ker syn := by
  rw [LinearMap.mem_ker, map_add, h1, hy, add_zero]
  constructor
  · intro h
    rw [h]
    exact add_self_zmod2 y
  · intro h
    calc syn X = syn X + (y + y) := by rw [add_self_zmod2, add_zero]
      _ = (syn X + y) + y := (add_assoc _ _ _).symm
      _ = y := by rw [h, zero_add]

/-- **C21-R11 (exact matching of outside pair syndromes; `fused.cpp:176-242`).**  Let `syn₃`
be the syndrome on the classes 1–3, `EB` the even vectors on the rows of a block, and `ρ`,
`repr` the output of the elimination on `EB` (`syn₃ (repr y) = y + ρ y`, `repr y ∈ EB`, `ρ`
vanishes on `syn₃ EB`); `sig` is any linear map applied to `ρ` (the 64-bit signature).  If
`L' = X + e₁ + ⋯ + e_j` with `X ∈ EB` has zero syndrome, then the signatures of the outside
events `e_i` sum to zero (a true solution is never missed by the join), and `X` differs from
the particular lift `x₀ = Σ repr (syn₃ e_i)` by an element of the local kernel
`K_B = EB ∩ ker syn₃`. -/
theorem exact_matching (syn₃ : (Q → ZMod 2) →ₗ[ZMod 2] Y)
    (EB : Submodule (ZMod 2) (Q → ZMod 2)) (ρ : Y →ₗ[ZMod 2] Y)
    (repr : Y →ₗ[ZMod 2] (Q → ZMod 2)) (sig : Y →ₗ[ZMod 2] S) (hrepr : ∀ y, repr y ∈ EB)
    (h1 : ∀ y, syn₃ (repr y) = y + ρ y) (h2 : ∀ x ∈ EB, ρ (syn₃ x) = 0) {X : Q → ZMod 2}
    (hX : X ∈ EB) {J : Type*} [Fintype J] (ev : J → Q → ZMod 2)
    (hzero : syn₃ (X + ∑ j, ev j) = 0) :
    ∑ j, sig (ρ (syn₃ (ev j))) = 0 ∧
      X + ∑ j, repr (syn₃ (ev j)) ∈ EB ∧ syn₃ (X + ∑ j, repr (syn₃ (ev j))) = 0 := by
  have hy : ∑ j, syn₃ (ev j) = syn₃ X := by
    rw [map_add, map_sum] at hzero
    calc ∑ j, syn₃ (ev j) = (syn₃ X + syn₃ X) + ∑ j, syn₃ (ev j) := by
          rw [add_self_zmod2, zero_add]
      _ = syn₃ X + (syn₃ X + ∑ j, syn₃ (ev j)) := add_assoc _ _ _
      _ = syn₃ X := by rw [hzero, add_zero]
  have hρ : ρ (∑ j, syn₃ (ev j)) = 0 := by
    rw [hy]
    exact h2 X hX
  have hx0 : ∑ j, repr (syn₃ (ev j)) = repr (∑ j, syn₃ (ev j)) := (map_sum repr _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_sum, ← map_sum, hρ, map_zero]
  · rw [hx0]
    exact EB.add_mem hX (hrepr _)
  · rw [hx0, map_add, h1, hρ, add_zero, hy]
    exact add_self_zmod2 _

end Elimination

/-! ### C21-R12, C21-R13: frozen coordinates -/

/-- **C21-R12.**  If `x` differs from `cur` by a combination of the kernel vectors `ker k`,
a coordinate on which all these vectors vanish (a coordinate outside `suffix[i]`) has the same
value in `x` and in `cur`. -/
theorem frozen_coord {κ : Type*} (ker : κ → Q → ZMod 2) {cur x : Q → ZMod 2}
    (hx : x - cur ∈ Submodule.span (ZMod 2) (Set.range ker)) {q : Q}
    (hq : ∀ k, ker k q = 0) : x q = cur q := by
  have key : ∀ z ∈ Submodule.span (ZMod 2) (Set.range ker), z q = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact hq k
    | zero => rfl
    | add y y' _ _ hy hy' =>
      rw [Pi.add_apply, hy, hy', add_zero]
    | smul a y _ hy =>
      rw [Pi.smul_apply, hy, smul_zero]
  have h := key _ hx
  rw [Pi.sub_apply, sub_eq_zero] at h
  exact h

/-- **C21-R12 (the weight bound, `fused.cpp:60-61`, `:84`, `:101`, `:138-139`).**  With `F`
a set of frozen coordinates: `|x| ≥ |cur ∩ F|`. -/
theorem frozen_weight_le {κ : Type*} (ker : κ → Q → ZMod 2) {cur x : Q → ZMod 2}
    (hx : x - cur ∈ Submodule.span (ZMod 2) (Set.range ker)) {F : Finset Q}
    (hF : ∀ q ∈ F, ∀ k, ker k q = 0) : (supp cur ∩ F).card ≤ wt x := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_inter.1 hq
  rw [mem_supp, frozen_coord ker hx (hF q hq2)]
  exact mem_supp.1 hq1

/-- **C21-R13 (row-occupancy filter of style 6, `fused.cpp:66-81`).**  If the target `x` has
at most 2 qubits on a row, the particular lift `cur = x₀` has at most 2 frozen coordinates set
on that row: a tuple of outside events whose lift has three is rejected without loss. -/
theorem frozen_row_le_two {κ : Type*} (ker : κ → Q → ZMod 2) {cur x : Q → ZMod 2}
    (hx : x - cur ∈ Submodule.span (ZMod 2) (Set.range ker)) {F : Finset Q}
    (hF : ∀ q ∈ F, ∀ k, ker k q = 0) {row : Finset Q} (hrow : (supp x ∩ row).card ≤ 2) :
    (supp cur ∩ F ∩ row).card ≤ 2 := by
  refine (Finset.card_le_card ?_).trans hrow
  intro q hq
  obtain ⟨hq1, hq3⟩ := Finset.mem_inter.1 hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_inter.1 hq1
  refine Finset.mem_inter.2 ⟨?_, hq3⟩
  rw [mem_supp, frozen_coord ker hx (hF q hq2)]
  exact mem_supp.1 hq1

/-! ### C21-R7: the evaluation-code lemma -/

section CodeWords

variable {k : ℕ}

/-- The word with a single one, at position `e`. -/
def unit (e : Fin k) : Fin k → ZMod 2 := Pi.single e 1

theorem unit_apply (e e' : Fin k) : unit e e' = if e' = e then 1 else 0 := by
  unfold unit
  rw [Pi.single_apply]

theorem w_add_self (x : Fin k → ZMod 2) : x + x = 0 := by
  funext i
  exact zmod2_add_self (x i)

theorem add_eq_of_add_eq {a b u₁ u₂ : Fin k → ZMod 2} (h : u₁ + a = u₂ + b) :
    a + b = u₁ + u₂ := by
  have h1 : a + b = (u₁ + a) + (u₁ + b) := by
    have h0 : (u₁ + a) + (u₁ + b) = (u₁ + u₁) + (a + b) := by abel
    rw [h0, w_add_self, zero_add]
  have h2 : (u₂ + b) + (u₁ + b) = (u₁ + u₂) + (b + b) := by abel
  rw [h1, h, h2, w_add_self, add_zero]

variable (C : Submodule (ZMod 2) (Fin k → ZMod 2))

/-- Sphere packing: if the code has no word of weight 1 or 2, the balls of radius 1 around the
code words are pairwise disjoint. -/
theorem sphere_packing (N1 : ∀ e, unit e ∉ C) (N2 : ∀ e e', e ≠ e' → unit e + unit e' ∉ C) :
    Function.Injective
      (fun x : C × Option (Fin k) => (x.1 : Fin k → ZMod 2) + x.2.elim 0 unit) := by
  rintro ⟨u, o⟩ ⟨u', o'⟩ h
  have h' : (u : Fin k → ZMod 2) + o.elim 0 unit = u' + o'.elim 0 unit := h
  have hsum := add_eq_of_add_eq h'
  have hmem : (u : Fin k → ZMod 2) + u' ∈ C := C.add_mem u.2 u'.2
  rw [← hsum] at hmem
  cases o with
  | none =>
    cases o' with
    | none =>
      simp only [Option.elim, add_zero] at h'
      exact Prod.ext (Subtype.ext h') rfl
    | some e' =>
      simp only [Option.elim, zero_add] at hmem
      exact absurd hmem (N1 e')
  | some e =>
    cases o' with
    | none =>
      simp only [Option.elim, add_zero] at hmem
      exact absurd hmem (N1 e)
    | some e' =>
      simp only [Option.elim] at hmem h'
      by_cases hee : e = e'
      · subst hee
        exact Prod.ext (Subtype.ext (add_right_cancel h')) rfl
      · exact absurd hmem (N2 e e' hee)

/-- A code with `2 ^ 11` words and length `k ≤ 15` without words of weight 1 or 2 has length
15 and is perfect: every word is a code word or at distance 1 from one. -/
theorem perfect_of_sphere (hC : Nat.card C = 2048) (hk : k ≤ 15) (N1 : ∀ e, unit e ∉ C)
    (N2 : ∀ e e', e ≠ e' → unit e + unit e' ∉ C) :
    k = 15 ∧ ∀ z : Fin k → ZMod 2, ∃ u ∈ C, z = u ∨ ∃ e, z = u + unit e := by
  classical
  have hinj := sphere_packing C N1 N2
  have hcard1 : Nat.card (C × Option (Fin k)) = 2048 * (k + 1) := by
    rw [Nat.card_prod, hC, Nat.card_eq_fintype_card]
    simp
  have hcard2 : Nat.card (Fin k → ZMod 2) = 2 ^ k := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [hcard1, hcard2] at hle
  have hk15 : k = 15 := by
    interval_cases k <;> first | rfl | (exfalso; norm_num at hle)
  refine ⟨hk15, fun z => ?_⟩
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [hcard1, hcard2, hk15]
    norm_num)
  obtain ⟨⟨u, o⟩, hz⟩ := hbij.2 z
  refine ⟨u, u.2, ?_⟩
  cases o with
  | none =>
    left
    simpa using hz.symm
  | some e =>
    right
    exact ⟨e, hz.symm⟩

/-- In a perfect code without words of weight 1 or 2, any two positions lie in the support of
a word of weight 3. -/
theorem triple_of_perfect (N1 : ∀ e, unit e ∉ C) (N2 : ∀ e e', e ≠ e' → unit e + unit e' ∉ C)
    (hS : ∀ z : Fin k → ZMod 2, ∃ u ∈ C, z = u ∨ ∃ e, z = u + unit e) {e e' : Fin k}
    (hne : e ≠ e') : ∃ g, g ≠ e ∧ g ≠ e' ∧ unit e + unit e' + unit g ∈ C := by
  obtain ⟨u, hu, h | ⟨g, h⟩⟩ := hS (unit e + unit e')
  · rw [← h] at hu
    exact absurd hu (N2 e e' hne)
  · have h3 : unit e + unit e' + unit g = u := by
      rw [h, add_assoc, w_add_self, add_zero]
    refine ⟨g, ?_, ?_, by rw [h3]; exact hu⟩
    · rintro rfl
      have h4 : unit g + unit e' + unit g = unit e' := by
        have h0 : unit g + unit e' + unit g = unit e' + (unit g + unit g) := by abel
        rw [h0, w_add_self, add_zero]
      rw [h4] at h3
      rw [← h3] at hu
      exact N1 e' hu
    · rintro rfl
      have h4 : unit e + unit g + unit g = unit e := by
        rw [add_assoc, w_add_self, add_zero]
      rw [h4] at h3
      rw [← h3] at hu
      exact N1 e hu

theorem exists_two_others (hk : 4 ≤ k) (e e' : Fin k) :
    ∃ g₁ g₂ : Fin k, g₁ ≠ e ∧ g₁ ≠ e' ∧ g₂ ≠ e ∧ g₂ ≠ e' ∧ g₁ ≠ g₂ := by
  have h1 : 1 < ((univ.erase e).erase e' : Finset (Fin k)).card := by
    have h2 := Finset.pred_card_le_card_erase (s := (univ.erase e : Finset (Fin k))) (a := e')
    have h3 := Finset.card_erase_of_mem (Finset.mem_univ e)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    omega
  obtain ⟨g₁, hg₁, g₂, hg₂, h12⟩ := Finset.one_lt_card.1 h1
  exact ⟨g₁, g₂, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg₁),
    Finset.ne_of_mem_erase hg₁, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg₂),
    Finset.ne_of_mem_erase hg₂, h12⟩

/-- In a perfect code without words of weight 1 or 2 (length at least 4), the code words
separate any two positions. -/
theorem sep_of_perfect (hk : 4 ≤ k) (N1 : ∀ e, unit e ∉ C)
    (N2 : ∀ e e', e ≠ e' → unit e + unit e' ∉ C)
    (hS : ∀ z : Fin k → ZMod 2, ∃ u ∈ C, z = u ∨ ∃ e, z = u + unit e) {e e' : Fin k}
    (hne : e ≠ e') : ∃ u ∈ C, u e ≠ u e' := by
  by_contra hcon
  push Not at hcon
  have key : ∀ g, g ≠ e → g ≠ e' → unit e + unit g + unit e' ∈ C := by
    intro g hge hge'
    obtain ⟨h, hhe, hhg, hmem⟩ := triple_of_perfect C N1 N2 hS (Ne.symm hge)
    have h1 := hcon _ hmem
    simp only [Pi.add_apply, unit_apply] at h1
    have hh : h = e' := by
      by_contra hne'
      simp [hge.symm, Ne.symm hhe, Ne.symm hne, Ne.symm hge', Ne.symm hne'] at h1
    rw [hh] at hmem
    exact hmem
  obtain ⟨g₁, g₂, h1, h1', h2, h2', h12⟩ := exists_two_others hk e e'
  have m1 := key g₁ h1 h1'
  have m2 := key g₂ h2 h2'
  have hsum : (unit e + unit g₁ + unit e') + (unit e + unit g₂ + unit e')
      = unit g₁ + unit g₂ := by
    have h0 : (unit e + unit g₁ + unit e') + (unit e + unit g₂ + unit e')
        = (unit g₁ + unit g₂) + ((unit e + unit e) + (unit e' + unit e')) := by abel
    rw [h0, w_add_self, w_add_self, add_zero, add_zero]
  have m3 := C.add_mem m1 m2
  rw [hsum] at m3
  exact N2 g₁ g₂ h12 m3

/-- Three positions that are pairwise congruent modulo the code. -/
def HasTriple : Prop :=
  ∃ e e' e'' : Fin k, e ≠ e' ∧ e ≠ e'' ∧ e' ≠ e'' ∧ unit e + unit e' ∈ C ∧
    unit e' + unit e'' ∈ C

theorem fiber_le_two [Fintype C] [DecidableEq (Fin k → ZMod 2)] (hno : ¬ HasTriple C)
    (z : Fin k → ZMod 2) :
    (univ.filter fun x : C × Fin k => (x.1 : Fin k → ZMod 2) + unit x.2 = z).card ≤ 2 := by
  by_contra hlt
  obtain ⟨x1, h1, x2, h2, x3, h3, h12, h13, h23⟩ := Finset.two_lt_card.1
    (by omega : 2 < (univ.filter fun x : C × Fin k =>
      (x.1 : Fin k → ZMod 2) + unit x.2 = z).card)
  rw [Finset.mem_filter] at h1 h2 h3
  have key : ∀ x y : C × Fin k, (x.1 : Fin k → ZMod 2) + unit x.2 = z →
      (y.1 : Fin k → ZMod 2) + unit y.2 = z → x ≠ y →
      x.2 ≠ y.2 ∧ unit x.2 + unit y.2 ∈ C := by
    intro x y hx hy hxy
    have h := add_eq_of_add_eq (hx.trans hy.symm)
    refine ⟨fun he => hxy ?_, by rw [h]; exact C.add_mem x.1.2 y.1.2⟩
    have h' := hx.trans hy.symm
    rw [he] at h'
    exact Prod.ext (Subtype.ext (add_right_cancel h')) he
  obtain ⟨n12, m12⟩ := key x1 x2 h1.2 h2.2 h12
  obtain ⟨n13, -⟩ := key x1 x3 h1.2 h3.2 h13
  obtain ⟨n23, m23⟩ := key x2 x3 h2.2 h3.2 h23
  exact hno ⟨x1.2, x2.2, x3.2, n12, n13, n23, m12, m23⟩

/-- Without a triple, every word is `u + unit e` for at most two pairs `(u, e)`; hence
`|C| k ≤ 2 |image|`. -/
theorem card_mul_le [Fintype C] [DecidableEq (Fin k → ZMod 2)] (hno : ¬ HasTriple C) :
    Nat.card C * k ≤ 2 * ((univ : Finset (C × Fin k)).image
      fun x => (x.1 : Fin k → ZMod 2) + unit x.2).card := by
  have h := Finset.card_le_mul_card_image
    (f := fun x : C × Fin k => (x.1 : Fin k → ZMod 2) + unit x.2) univ 2
    (fun z _ => fiber_le_two C hno z)
  rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h

/-- A code with `2 ^ 12` words and length `k ≤ 14` has a triple. -/
theorem hasTriple_of_card (hC : Nat.card C = 4096) (hk : k ≤ 14) : HasTriple C := by
  classical
  by_contra hno
  have : Fintype C := Fintype.ofFinite C
  have h1 := card_mul_le C hno
  have h2 : ((univ : Finset (C × Fin k)).image
      fun x => (x.1 : Fin k → ZMod 2) + unit x.2).card ≤ 2 ^ k := by
    have h3 := Finset.card_le_univ ((univ : Finset (C × Fin k)).image
      fun x => (x.1 : Fin k → ZMod 2) + unit x.2)
    simpa using h3
  have h4 : 4096 ≤ 2 ^ k := by
    have h5 := Nat.card_le_card_of_injective (Subtype.val : C → (Fin k → ZMod 2))
      Subtype.val_injective
    rw [hC, Nat.card_eq_fintype_card] at h5
    simpa using h5
  rw [hC] at h1
  interval_cases k <;> omega

theorem pair_sum (x a b : Fin k → ZMod 2) : (x + a) + (x + b) = a + b := by
  have h0 : (x + a) + (x + b) = (x + x) + (a + b) := by abel
  rw [h0, w_add_self, zero_add]

end CodeWords

section Fifteen

variable (C : Submodule (ZMod 2) (Fin 15 → ZMod 2))

/-- Length 15, `2 ^ 12` words, no triple: every word is `u + unit e` with `u` in the code. -/
theorem surj_of_no_triple (hC : Nat.card C = 4096) (hno : ¬ HasTriple C) :
    ∀ z : Fin 15 → ZMod 2, ∃ u ∈ C, ∃ e, z = u + unit e := by
  classical
  have : Fintype C := Fintype.ofFinite C
  intro z
  by_contra hz
  push Not at hz
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin 15 → ZMod 2), I = (univ : Finset (C × Fin 15)).image
      (fun x => (x.1 : Fin 15 → ZMod 2) + unit x.2) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin 15 → ZMod 2), T = (univ : Finset C).image
      (fun c : C => z + (c : Fin 15 → ZMod 2)) := ⟨_, rfl⟩
  have hTcard : T.card = 4096 := by
    rw [hT, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h)),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hC]
  have hdisj : Disjoint I T := by
    rw [Finset.disjoint_left]
    intro w hwI hwT
    rw [hI] at hwI
    rw [hT] at hwT
    obtain ⟨⟨u, e⟩, -, rfl⟩ := Finset.mem_image.1 hwI
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hwT
    have hc' : z + (c : Fin 15 → ZMod 2) = (u : Fin 15 → ZMod 2) + unit e := hc
    refine hz ((u : Fin 15 → ZMod 2) + c) (C.add_mem u.2 c.2) e ?_
    calc z = z + ((c : Fin 15 → ZMod 2) + c) := by rw [w_add_self, add_zero]
      _ = (z + c) + c := (add_assoc _ _ _).symm
      _ = ((u : Fin 15 → ZMod 2) + unit e) + c := by rw [hc']
      _ = (u : Fin 15 → ZMod 2) + c + unit e := by abel
  have h1 := card_mul_le C hno
  rw [← hI, hC] at h1
  have h2 : (I ∪ T).card ≤ 2 ^ 15 := by
    have h3 := Finset.card_le_univ (I ∪ T)
    simpa using h3
  rw [Finset.card_union_of_disjoint hdisj, hTcard] at h2
  norm_num at h2
  omega

theorem unit_mem_of_surj (hsurj : ∀ z : Fin 15 → ZMod 2, ∃ u ∈ C, ∃ e, z = u + unit e) :
    ∃ e₀, unit e₀ ∈ C := by
  obtain ⟨u, hu, e, h⟩ := hsurj 0
  refine ⟨e, ?_⟩
  have h1 : unit e = u := by
    calc unit e = (u + u) + unit e := by rw [w_add_self, zero_add]
      _ = u + (u + unit e) := add_assoc _ _ _
      _ = u := by rw [← h, add_zero]
  rw [h1]
  exact hu

theorem exists_pair_avoiding (hC : Nat.card C = 4096) (e₀ : Fin 15) :
    ∃ e e', e ≠ e' ∧ e ≠ e₀ ∧ e' ≠ e₀ ∧ unit e + unit e' ∈ C := by
  classical
  have : Fintype C := Fintype.ofFinite C
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn (fun x : C × Fin 15 => (x.1 : Fin 15 → ZMod 2) + unit x.2)
      (((univ : Finset C) ×ˢ (univ.erase e₀) : Finset (C × Fin 15)) : Set (C × Fin 15)) := by
    intro x hx y hy hxy
    have hx2 := Finset.ne_of_mem_erase (Finset.mem_product.1 (Finset.mem_coe.1 hx)).2
    have hy2 := Finset.ne_of_mem_erase (Finset.mem_product.1 (Finset.mem_coe.1 hy)).2
    have hxy' : (x.1 : Fin 15 → ZMod 2) + unit x.2 = y.1 + unit y.2 := hxy
    by_cases he : x.2 = y.2
    · rw [he] at hxy'
      exact Prod.ext (Subtype.ext (add_right_cancel hxy')) he
    · exfalso
      have h := add_eq_of_add_eq hxy'
      exact hcon x.2 y.2 he hx2 hy2 (by rw [h]; exact C.add_mem x.1.2 y.1.2)
  have hle := Finset.card_le_card_of_injOn (t := (univ : Finset (Fin 15 → ZMod 2))) _
    (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card, hC,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
  simp at hle

theorem sep_of_no_triple (hno : ¬ HasTriple C)
    (hsurj : ∀ z : Fin 15 → ZMod 2, ∃ u ∈ C, ∃ e, z = u + unit e) {e e' : Fin 15}
    (hne : e ≠ e') : ∃ u ∈ C, u e ≠ u e' := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ g, g ≠ e → g ≠ e' → unit g ∈ C ∨ unit e + unit e' + unit g ∈ C := by
    intro g hge hge'
    obtain ⟨u, hu, h, hz⟩ := hsurj (unit e + unit g)
    have hu' : unit e + unit g + unit h = u := by rw [hz, add_assoc, w_add_self, add_zero]
    have h1 := hcon u hu
    rw [← hu'] at h1
    simp only [Pi.add_apply, unit_apply] at h1
    by_cases hhe : h = e
    · left
      have h2 : unit e + unit g + unit e = unit g := by
        have h0 : unit e + unit g + unit e = unit g + (unit e + unit e) := by abel
        rw [h0, w_add_self, add_zero]
      rw [hhe, h2] at hu'
      rw [hu']
      exact hu
    · by_cases hhe' : h = e'
      · right
        have h2 : unit e + unit e' + unit g = unit e + unit g + unit e' := by abel
        rw [h2, ← hhe', hu']
        exact hu
      · exfalso
        simp [hge.symm, Ne.symm hhe, Ne.symm hne, Ne.symm hge', Ne.symm hhe'] at h1
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin 15), G = (univ.erase e).erase e' := ⟨_, rfl⟩
  have hGcard : G.card = 13 := by
    rw [hG, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hGmem : ∀ g ∈ G, g ≠ e ∧ g ≠ e' := by
    intro g hg
    rw [hG] at hg
    exact ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg), Finset.ne_of_mem_erase hg⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun g => unit g ∈ C)
  rcases (by omega : 2 < (G.filter fun g => unit g ∈ C).card ∨
      2 < (G.filter fun g => ¬ unit g ∈ C).card) with h | h
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
    exact hno ⟨a, b, c, hab, hac, hbc,
      C.add_mem (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2,
      C.add_mem (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hc).2⟩
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
    have m : ∀ g ∈ G.filter (fun g => ¬ unit g ∈ C), unit e + unit e' + unit g ∈ C := by
      intro g hg
      obtain ⟨hg1, hg2⟩ := Finset.mem_filter.1 hg
      exact (key g (hGmem g hg1).1 (hGmem g hg1).2).resolve_left hg2
    have mab := C.add_mem (m a ha) (m b hb)
    have mbc := C.add_mem (m b hb) (m c hc)
    rw [pair_sum] at mab mbc
    exact hno ⟨a, b, c, hab, hac, hbc, mab, mbc⟩

end Fifteen

section Eval

variable {k : ℕ}

/-- The word with ones exactly on `S`. -/
def ind (S : Finset (Fin k)) : Fin k → ZMod 2 := fun x => if x ∈ S then 1 else 0

theorem ind_of_mem {S : Finset (Fin k)} {x : Fin k} (h : x ∈ S) : ind S x = 1 := by
  simp [ind, h]

theorem ind_of_notMem {S : Finset (Fin k)} {x : Fin k} (h : x ∉ S) : ind S x = 0 := by
  simp [ind, h]

theorem ind_empty : ind (∅ : Finset (Fin k)) = 0 := by
  funext x
  simp [ind]

theorem unit_add_ind {S : Finset (Fin k)} {e : Fin k} (h : e ∉ S) :
    unit e + ind S = ind (insert e S) := by
  funext x
  simp only [Pi.add_apply, unit_apply, ind, Finset.mem_insert]
  by_cases hx : x = e
  · subst hx
    simp [h]
  · simp [hx]

theorem unit_eq_ind (e : Fin k) : unit e = ind {e} := by
  funext x
  simp [unit_apply, ind]

theorem unit_add_unit {e e' : Fin k} (h : e ≠ e') : unit e + unit e' = ind {e, e'} := by
  rw [unit_eq_ind e', unit_add_ind (by simpa using h)]

theorem unit_triple {e e' e'' : Fin k} (h12 : e ≠ e') (h13 : e ≠ e'') (h23 : e' ≠ e'') :
    unit e + unit e' + unit e'' = ind {e, e', e''} := by
  rw [add_assoc, unit_add_unit h23, unit_add_ind (by simp [h12, h13])]

/-- The affine function `x ↦ a · x + c` on `F₂¹¹`. -/
def aff (a : Fin 11 → ZMod 2) (c : ZMod 2) (x : Fin 11 → ZMod 2) : ZMod 2 := ∑ i, a i * x i + c

/-- Evaluation of the affine functions (gradient, constant) at the `k` labels. -/
def ev (lam : Fin k → Fin 11 → ZMod 2) :
    ((Fin 11 → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun f := fun e => aff f.1 f.2 (lam e)
  map_add' f g := by
    funext e
    show aff (f.1 + g.1) (f.2 + g.2) (lam e) = aff f.1 f.2 (lam e) + aff g.1 g.2 (lam e)
    simp only [aff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r f := by
    funext e
    show aff (r • f.1) (r • f.2) (lam e) = r • aff f.1 f.2 (lam e)
    simp only [aff, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

variable (lam : Fin k → Fin 11 → ZMod 2)

theorem ev_apply (f : (Fin 11 → ZMod 2) × ZMod 2) (e : Fin k) :
    ev lam f e = aff f.1 f.2 (lam e) := rfl

theorem ev_grad_zero {f : (Fin 11 → ZMod 2) × ZMod 2} (h : f.1 = 0) (e : Fin k) :
    ev lam f e = f.2 := by
  rw [ev_apply, h]
  simp [aff]

theorem ev_congr_label (f : (Fin 11 → ZMod 2) × ZMod 2) {e e' : Fin k} (h : lam e = lam e') :
    ev lam f e = ev lam f e' := by
  rw [ev_apply, ev_apply, h]

theorem grad_ne_zero_of_ker (hk1 : 1 ≤ k) {f : (Fin 11 → ZMod 2) × ZMod 2}
    (hf : ev lam f = 0) (hne : f ≠ 0) : f.1 ≠ 0 := by
  intro h
  apply hne
  have h1 := ev_grad_zero lam h (⟨0, hk1⟩ : Fin k)
  rw [hf] at h1
  exact Prod.ext h h1.symm

theorem grad_ne_zero_of_ind {f : (Fin 11 → ZMod 2) × ZMod 2} {S : Finset (Fin k)}
    (hf : ev lam f = ind S) (hS : S.Nonempty) (hcard : S.card < k) : f.1 ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := hS
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hcard)
  have h1 := ev_grad_zero lam h e
  have h2 := ev_grad_zero lam h x
  rw [hf] at h1 h2
  rw [ind_of_mem he] at h1
  rw [ind_of_notMem hx] at h2
  rw [← h2] at h1
  exact one_ne_zero h1

theorem grad_ne_of_add {f₁ f₂ : (Fin 11 → ZMod 2) × ZMod 2} (h : (f₁ + f₂).1 ≠ 0) :
    f₁.1 ≠ f₂.1 := by
  intro heq
  apply h
  show f₁.1 + f₂.1 = 0
  rw [heq]
  exact add_self_zmod2 _

theorem card_ker_mul_card_range :
    Nat.card (LinearMap.ker (ev lam)) * Nat.card (LinearMap.range (ev lam)) = 4096 := by
  have h := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker (ev lam))
  have h2 := Nat.card_congr (ev lam).quotKerEquivRange.toEquiv
  rw [h2] at h
  have h3 : Nat.card ((Fin 11 → ZMod 2) × ZMod 2) = 4096 := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [h3] at h
  exact h.symm

/-- The shapes of the two words `(f₁, f₂)` evaluated on the events (supports `S₁`, `S₂`). -/
def WordShape (S₁ S₂ : Finset (Fin k)) : Prop :=
  (S₁ = ∅ ∧ S₂ = ∅) ∨
  (S₁ = ∅ ∧ ∃ e, S₂ = {e}) ∨
  (S₁ = ∅ ∧ ∃ e e', e ≠ e' ∧ S₂ = {e, e'}) ∨
  (∃ e e' e'', e ≠ e' ∧ e ≠ e'' ∧ e' ≠ e'' ∧ S₁ = {e, e'} ∧ S₂ = {e', e''}) ∨
  (k = 15 ∧ Function.Injective lam ∧ S₁ = ∅ ∧
    ∃ e e' e'', e ≠ e' ∧ e ≠ e'' ∧ e' ≠ e'' ∧ S₂ = {e, e', e''}) ∨
  (k = 15 ∧ Function.Injective lam ∧
    ∃ e₀ e e', e₀ ≠ e ∧ e₀ ≠ e' ∧ e ≠ e' ∧ S₁ = {e₀} ∧ S₂ = {e, e'})

/-- What the code-level analysis produces. -/
def WordGoal : Prop :=
  ∃ f₁ f₂ : (Fin 11 → ZMod 2) × ZMod 2, f₁.1 ≠ 0 ∧ f₂.1 ≠ 0 ∧ f₁.1 ≠ f₂.1 ∧
    ∃ S₁ S₂ : Finset (Fin k), ev lam f₁ = ind S₁ ∧ ev lam f₂ = ind S₂ ∧ WordShape lam S₁ S₂

theorem wordGoal_of_one {f₁ : (Fin 11 → ZMod 2) × ZMod 2} (hf₁ : ev lam f₁ = 0)
    (g1 : f₁.1 ≠ 0) {S₂ : Finset (Fin k)} (hmem : ind S₂ ∈ LinearMap.range (ev lam))
    (hne : S₂.Nonempty) (hlt : S₂.card < k) (hshape : WordShape lam ∅ S₂) : WordGoal lam := by
  obtain ⟨f₂, hf₂⟩ := hmem
  refine ⟨f₁, f₂, g1, grad_ne_zero_of_ind lam hf₂ hne hlt, ?_, ∅, S₂, by rw [hf₁, ind_empty],
    hf₂, hshape⟩
  apply grad_ne_of_add
  exact grad_ne_zero_of_ind lam (by rw [map_add, hf₁, zero_add, hf₂]) hne hlt

theorem wordGoal_of_two {S₁ S₂ S₃ : Finset (Fin k)}
    (m1 : ind S₁ ∈ LinearMap.range (ev lam)) (m2 : ind S₂ ∈ LinearMap.range (ev lam))
    (hsum : ind S₁ + ind S₂ = ind S₃) (n1 : S₁.Nonempty) (c1 : S₁.card < k)
    (n2 : S₂.Nonempty) (c2 : S₂.card < k) (n3 : S₃.Nonempty) (c3 : S₃.card < k)
    (hshape : WordShape lam S₁ S₂) : WordGoal lam := by
  obtain ⟨f₁, hf₁⟩ := m1
  obtain ⟨f₂, hf₂⟩ := m2
  refine ⟨f₁, f₂, grad_ne_zero_of_ind lam hf₁ n1 c1, grad_ne_zero_of_ind lam hf₂ n2 c2, ?_,
    S₁, S₂, hf₁, hf₂, hshape⟩
  apply grad_ne_of_add
  exact grad_ne_zero_of_ind lam (by rw [map_add, hf₁, hf₂, hsum]) n3 c3

theorem pow_bound {k m : ℕ} (h : 2 ^ m ≤ 2 ^ k) : m ≤ k :=
  (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-- The code-level analysis: the evaluation code of at most 15 points of `F₂¹¹` contains two
words of one of the six shapes. -/
theorem exists_word_shape (hk1 : 1 ≤ k) (hk : k ≤ 15) : WordGoal lam := by
  classical
  have hcard := card_ker_mul_card_range lam
  have : Fintype (LinearMap.ker (ev lam)) := Fintype.ofFinite _
  have hKpos : 0 < Nat.card (LinearMap.ker (ev lam)) := Nat.card_pos
  have hsepinj : (∀ e e' : Fin k, e ≠ e' → ∃ u ∈ LinearMap.range (ev lam), u e ≠ u e') →
      Function.Injective lam := by
    intro hsep x y hxy
    by_contra hne
    obtain ⟨u, ⟨f, rfl⟩, hu⟩ := hsep x y hne
    exact hu (ev_congr_label lam f hxy)
  have hsize : ∀ m : ℕ, Nat.card (LinearMap.range (ev lam)) = 2 ^ m → m ≤ k := by
    intro m hm
    have h5 := Nat.card_le_card_of_injective
      (Subtype.val : LinearMap.range (ev lam) → (Fin k → ZMod 2)) Subtype.val_injective
    rw [hm, Nat.card_eq_fintype_card] at h5
    exact pow_bound (by simpa using h5)
  rcases (by omega : Nat.card (LinearMap.ker (ev lam)) = 1 ∨
      Nat.card (LinearMap.ker (ev lam)) = 2 ∨ 3 ≤ Nat.card (LinearMap.ker (ev lam)))
    with hK | hK | hK
  · -- the evaluation is injective: `2 ^ 12` words
    have hR : Nat.card (LinearMap.range (ev lam)) = 4096 := by
      rw [hK] at hcard
      omega
    have hk12 : 12 ≤ k := hsize 12 (by rw [hR]; norm_num)
    by_cases hT : HasTriple (LinearMap.range (ev lam))
    · obtain ⟨e, e', e'', h12, h13, h23, m1, m2⟩ := hT
      have hsum : ind {e, e'} + ind {e', e''} = ind {e, e''} := by
        rw [← unit_add_unit h12, ← unit_add_unit h23, ← unit_add_unit h13]
        have h0 : (unit e + unit e') + (unit e' + unit e'')
            = (unit e + unit e'') + (unit e' + unit e') := by abel
        rw [h0, w_add_self, add_zero]
      rw [unit_add_unit h12] at m1
      rw [unit_add_unit h23] at m2
      exact wordGoal_of_two lam m1 m2 hsum ⟨e, by simp⟩
        (by rw [Finset.card_eq_two.2 ⟨_, _, h12, rfl⟩]; omega) ⟨e', by simp⟩
        (by rw [Finset.card_eq_two.2 ⟨_, _, h23, rfl⟩]; omega) ⟨e, by simp⟩
        (by rw [Finset.card_eq_two.2 ⟨_, _, h13, rfl⟩]; omega)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, e', e'', h12, h13, h23, rfl, rfl⟩))))
    · have hk15 : k = 15 := by
        by_contra hne
        exact hT (hasTriple_of_card _ hR (by omega))
      subst hk15
      have hsurj := surj_of_no_triple _ hR hT
      obtain ⟨e₀, he₀⟩ := unit_mem_of_surj _ hsurj
      obtain ⟨e, e', hne, hn1, hn2, hpair⟩ := exists_pair_avoiding _ hR e₀
      have hinj : Function.Injective lam :=
        hsepinj fun a b hab => sep_of_no_triple _ hT hsurj hab
      have hsum : ind {e₀} + ind {e, e'} = ind {e₀, e, e'} := by
        rw [← unit_eq_ind]
        exact unit_add_ind (by simp [Ne.symm hn1, Ne.symm hn2])
      rw [unit_eq_ind] at he₀
      rw [unit_add_unit hne] at hpair
      exact wordGoal_of_two lam he₀ hpair hsum ⟨e₀, by simp⟩ (by simp) ⟨e, by simp⟩
        (by rw [Finset.card_eq_two.2 ⟨_, _, hne, rfl⟩]; norm_num) ⟨e₀, by simp⟩
        (by rw [Finset.card_eq_three.2 ⟨_, _, _, Ne.symm hn1, Ne.symm hn2, hne, rfl⟩]; norm_num)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl, hinj, e₀, e, e', Ne.symm hn1, Ne.symm hn2, hne, rfl, rfl⟩)))))
  · -- one nonzero affine function vanishes on all labels: `2 ^ 11` words
    have hR : Nat.card (LinearMap.range (ev lam)) = 2048 := by
      rw [hK] at hcard
      omega
    have hk11 : 11 ≤ k := hsize 11 (by rw [hR]; norm_num)
    obtain ⟨f₁, hf₁, h1⟩ : ∃ f₁, ev lam f₁ = 0 ∧ f₁ ≠ 0 := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hK
      obtain ⟨x, -, y, -, hxy⟩ := Finset.one_lt_card.1
        (by omega : 1 < (univ : Finset (LinearMap.ker (ev lam))).card)
      by_cases h0 : (x : (Fin 11 → ZMod 2) × ZMod 2) = 0
      · exact ⟨y, LinearMap.mem_ker.1 y.2, fun h => hxy (Subtype.ext (h0.trans h.symm))⟩
      · exact ⟨x, LinearMap.mem_ker.1 x.2, h0⟩
    have g1 := grad_ne_zero_of_ker lam hk1 hf₁ h1
    by_cases hN1 : ∃ e, unit e ∈ LinearMap.range (ev lam)
    · obtain ⟨e, he⟩ := hN1
      rw [unit_eq_ind] at he
      exact wordGoal_of_one lam hf₁ g1 he ⟨e, Finset.mem_singleton_self e⟩
        (by rw [Finset.card_singleton]; omega) (Or.inr (Or.inl ⟨rfl, e, rfl⟩))
    · by_cases hN2 : ∃ e e', e ≠ e' ∧ unit e + unit e' ∈ LinearMap.range (ev lam)
      · obtain ⟨e, e', hne, he⟩ := hN2
        rw [unit_add_unit hne] at he
        exact wordGoal_of_one lam hf₁ g1 he ⟨e, by simp⟩
          (by rw [Finset.card_eq_two.2 ⟨_, _, hne, rfl⟩]; omega)
          (Or.inr (Or.inr (Or.inl ⟨rfl, e, e', hne, rfl⟩)))
      · push Not at hN1 hN2
        obtain ⟨hk15, hS⟩ := perfect_of_sphere _ hR hk hN1 hN2
        subst hk15
        obtain ⟨g, hg0, hg1, hmem⟩ := triple_of_perfect _ hN1 hN2 hS
          (show (0 : Fin 15) ≠ 1 by decide)
        rw [unit_triple (by decide) (Ne.symm hg0) (Ne.symm hg1)] at hmem
        have hinj : Function.Injective lam :=
          hsepinj fun e e' hne => sep_of_perfect _ (by norm_num) hN1 hN2 hS hne
        exact wordGoal_of_one lam hf₁ g1 hmem ⟨0, by simp⟩
          (by
            rw [Finset.card_eq_three.2
              ⟨0, 1, g, by decide, Ne.symm hg0, Ne.symm hg1, rfl⟩]
            norm_num)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, hinj, rfl, 0, 1, g, by decide, Ne.symm hg0, Ne.symm hg1, rfl⟩)))))
  · -- two independent affine functions vanish on all labels
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hK
    obtain ⟨x, -, y, -, z, -, hxy, hxz, hyz⟩ := Finset.two_lt_card.1
      (by omega : 2 < (univ : Finset (LinearMap.ker (ev lam))).card)
    obtain ⟨f₁, f₂, hf₁, hf₂, h1, h2, h12⟩ : ∃ f₁ f₂ : (Fin 11 → ZMod 2) × ZMod 2,
        ev lam f₁ = 0 ∧ ev lam f₂ = 0 ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₁ ≠ f₂ := by
      have hx := LinearMap.mem_ker.1 x.2
      have hy := LinearMap.mem_ker.1 y.2
      have hz := LinearMap.mem_ker.1 z.2
      have nxy : (x : (Fin 11 → ZMod 2) × ZMod 2) ≠ y := fun h => hxy (Subtype.ext h)
      have nxz : (x : (Fin 11 → ZMod 2) × ZMod 2) ≠ z := fun h => hxz (Subtype.ext h)
      have nyz : (y : (Fin 11 → ZMod 2) × ZMod 2) ≠ z := fun h => hyz (Subtype.ext h)
      by_cases h0 : (x : (Fin 11 → ZMod 2) × ZMod 2) = 0
      · exact ⟨y, z, hy, hz, fun h => nxy (h0.trans h.symm), fun h => nxz (h0.trans h.symm),
          nyz⟩
      · by_cases h0' : (y : (Fin 11 → ZMod 2) × ZMod 2) = 0
        · exact ⟨x, z, hx, hz, h0, fun h => nyz (h0'.trans h.symm), nxz⟩
        · exact ⟨x, y, hx, hy, h0, h0', nxy⟩
    refine ⟨f₁, f₂, grad_ne_zero_of_ker lam hk1 hf₁ h1, grad_ne_zero_of_ker lam hk1 hf₂ h2, ?_,
      ∅, ∅, by rw [hf₁, ind_empty], by rw [hf₂, ind_empty], Or.inl ⟨rfl, rfl⟩⟩
    apply grad_ne_of_add
    apply grad_ne_zero_of_ker lam hk1 (by rw [map_add, hf₁, hf₂, add_zero])
    intro h
    apply h12
    calc f₁ = f₁ + (f₂ + f₂) := by rw [add_self_zmod2, add_zero]
      _ = (f₁ + f₂) + f₂ := (add_assoc _ _ _).symm
      _ = f₂ := by rw [h, zero_add]

/-- The six patterns of C21-R7 for `k` events with labels `lam` and joint values
`c e = (f₁ (lam e), f₂ (lam e))`; `Z = {e : c e = (0,0)}` is the main flat, the other events
are *outside*.
1. no event is outside;
2. exactly one event is outside;
3. exactly two events are outside, with the same value;
4. exactly three events are outside, with three different values, and `|Z| ≤ 11`, or `k = 15`
   and the labels of `Z` occupy at most 11 points, or `k = 15` and all labels are distinct;
5. `k = 15`, all labels distinct, exactly three events outside, with the same value;
6. `k = 15`, all labels distinct, exactly three events outside, two with one value and one
   with another. -/
def FlatPattern (c : Fin k → ZMod 2 × ZMod 2) (lam : Fin k → Fin 11 → ZMod 2) : Prop :=
  (univ.filter fun e => c e ≠ 0) = ∅ ∨
  (univ.filter fun e => c e ≠ 0).card = 1 ∨
  ((univ.filter fun e => c e ≠ 0).card = 2 ∧
    ∀ e ∈ univ.filter (fun e => c e ≠ 0), ∀ e' ∈ univ.filter (fun e => c e ≠ 0), c e = c e') ∨
  ((univ.filter fun e => c e ≠ 0).card = 3 ∧
    (∀ e ∈ univ.filter (fun e => c e ≠ 0), ∀ e' ∈ univ.filter (fun e => c e ≠ 0),
      c e = c e' → e = e') ∧
    ((univ.filter fun e => c e = 0).card ≤ 11 ∨
      (k = 15 ∧ ((univ.filter fun e => c e = 0).image lam).card ≤ 11) ∨
      (k = 15 ∧ Function.Injective lam))) ∨
  (k = 15 ∧ Function.Injective lam ∧ (univ.filter fun e => c e ≠ 0).card = 3 ∧
    ∀ e ∈ univ.filter (fun e => c e ≠ 0), ∀ e' ∈ univ.filter (fun e => c e ≠ 0), c e = c e') ∨
  (k = 15 ∧ Function.Injective lam ∧
    ∃ e₀ e₁ e₂ : Fin k, e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ ∧
      (univ.filter fun e => c e ≠ 0) = {e₀, e₁, e₂} ∧ c e₁ = c e₂ ∧ c e₀ ≠ c e₁)

theorem out_ind (S₁ S₂ : Finset (Fin k)) :
    (univ.filter fun x => ((ind S₁ x, ind S₂ x) : ZMod 2 × ZMod 2) ≠ 0) = S₁ ∪ S₂ := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq,
    Prod.mk_eq_zero, ind]
  by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp [h1, h2]

theorem c_eq_iff (S₁ S₂ : Finset (Fin k)) (x y : Fin k) :
    ((ind S₁ x, ind S₂ x) : ZMod 2 × ZMod 2) = (ind S₁ y, ind S₂ y) ↔
      ((x ∈ S₁ ↔ y ∈ S₁) ∧ (x ∈ S₂ ↔ y ∈ S₂)) := by
  simp only [Prod.mk.injEq, ind]
  by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> by_cases h3 : y ∈ S₁ <;>
    by_cases h4 : y ∈ S₂ <;> simp [h1, h2, h3, h4]

theorem card_zero_add (S₁ S₂ : Finset (Fin k)) :
    (univ.filter fun x => ((ind S₁ x, ind S₂ x) : ZMod 2 × ZMod 2) = 0).card
      + (S₁ ∪ S₂).card = k := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun x => ((ind S₁ x, ind S₂ x) : ZMod 2 × ZMod 2) = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← out_ind S₁ S₂]
  exact h

theorem flatPattern_of_shape (hk : k ≤ 15) {S₁ S₂ : Finset (Fin k)}
    (h : WordShape lam S₁ S₂)
    (hdep : ∀ x y, lam x = lam y →
      ((ind S₁ x, ind S₂ x) : ZMod 2 × ZMod 2) = (ind S₁ y, ind S₂ y)) :
    FlatPattern (fun e => (ind S₁ e, ind S₂ e)) lam := by
  classical
  unfold FlatPattern
  simp only [out_ind]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, e, rfl⟩ | ⟨rfl, e, e', hne, rfl⟩ |
    ⟨e, e', e'', h12, h13, h23, rfl, rfl⟩ |
    ⟨hk15, hinj, rfl, e, e', e'', h12, h13, h23, rfl⟩ |
    ⟨hk15, hinj, e₀, e, e', h1, h2, h3, rfl, rfl⟩
  · exact Or.inl (Finset.empty_union _)
  · refine Or.inr (Or.inl ?_)
    rw [Finset.empty_union, Finset.card_singleton]
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · rw [Finset.empty_union]
      exact Finset.card_eq_two.2 ⟨e, e', hne, rfl⟩
    · intro x hx y hy
      rw [Finset.empty_union] at hx hy
      rw [c_eq_iff]
      exact ⟨by simp, fun _ => hy, fun _ => hx⟩
  · have hU : ({e, e'} ∪ {e', e''} : Finset (Fin k)) = {e, e', e''} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hZ := card_zero_add ({e, e'} : Finset (Fin k)) {e', e''}
    rw [hU] at hZ ⊢
    have hc3 : ({e, e', e''} : Finset (Fin k)).card = 3 :=
      Finset.card_eq_three.2 ⟨e, e', e'', h12, h13, h23, rfl⟩
    rw [hc3] at hZ
    have hinjout : ∀ x ∈ ({e, e', e''} : Finset (Fin k)), ∀ y ∈ ({e, e', e''} : Finset (Fin k)),
        ((ind {e, e'} x, ind {e', e''} x) : ZMod 2 × ZMod 2) = (ind {e, e'} y, ind {e', e''} y)
          → x = y := by
      intro x hx y hy hc
      rw [c_eq_iff] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hc
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hc ⊢ <;>
        simp [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23] at hc
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hc3, hinjout, ?_⟩)))
    by_cases hk14 : k ≤ 14
    · left
      omega
    · have hk15 : k = 15 := by omega
      by_cases himg : ((univ.filter fun x =>
          ((ind {e, e'} x, ind {e', e''} x) : ZMod 2 × ZMod 2) = 0).image lam).card ≤ 11
      · exact Or.inr (Or.inl ⟨hk15, himg⟩)
      · refine Or.inr (Or.inr ⟨hk15, ?_⟩)
        have hle := Finset.card_image_le (s := univ.filter fun x =>
          ((ind {e, e'} x, ind {e', e''} x) : ZMod 2 × ZMod 2) = 0) (f := lam)
        have hinjOn := Finset.card_image_iff.1 (by omega :
          ((univ.filter fun x =>
            ((ind {e, e'} x, ind {e', e''} x) : ZMod 2 × ZMod 2) = 0).image lam).card
          = (univ.filter fun x =>
            ((ind {e, e'} x, ind {e', e''} x) : ZMod 2 × ZMod 2) = 0).card)
        intro x y hxy
        have hc := hdep x y hxy
        by_cases hx : ((ind {e, e'} x, ind {e', e''} x) : ZMod 2 × ZMod 2) = 0
        · have hy : ((ind {e, e'} y, ind {e', e''} y) : ZMod 2 × ZMod 2) = 0 := by
            rw [← hc]
            exact hx
          exact hinjOn (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩))
            (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)) hxy
        · have hy : ((ind {e, e'} y, ind {e', e''} y) : ZMod 2 × ZMod 2) ≠ 0 := by
            rw [← hc]
            exact hx
          have hxo : x ∈ ({e, e', e''} : Finset (Fin k)) := by
            rw [← hU, ← out_ind]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
          have hyo : y ∈ ({e, e', e''} : Finset (Fin k)) := by
            rw [← hU, ← out_ind]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
          exact hinjout x hxo y hyo hc
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk15, hinj, ?_, ?_⟩))))
    · rw [Finset.empty_union]
      exact Finset.card_eq_three.2 ⟨e, e', e'', h12, h13, h23, rfl⟩
    · intro x hx y hy
      rw [Finset.empty_union] at hx hy
      rw [c_eq_iff]
      exact ⟨by simp, fun _ => hy, fun _ => hx⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk15, hinj, e₀, e, e', h1, h2, h3, (Finset.insert_eq e₀ {e, e'}).symm, ?_, ?_⟩))))
    · rw [c_eq_iff]
      simp [Ne.symm h1, Ne.symm h2]
    · rw [Ne, c_eq_iff]
      simp [Ne.symm h1]

/-- **C21-R7 (evaluation-code lemma, "T21-1").**  For `1 ≤ k ≤ 15` points `lam e` of `F₂¹¹`
(repetitions allowed) there are affine functions `f₁ = a₁ · x + c₁`, `f₂ = a₂ · x + c₂` with
linearly independent gradients (over `F₂`: `a₁ ≠ 0`, `a₂ ≠ 0`, `a₁ ≠ a₂`) such that the joint
values `(f₁, f₂)` on the points show one of the six patterns of `FlatPattern`.

Proof.  `C` is the code of the evaluations of the 4096 affine functions at the `k` points and
`K` the kernel of the evaluation, `|K| |C| = 4096`.
* `|K| ≥ 4`: two independent functions vanish on all points (pattern 1).
* `|K| = 2`, `|C| = 2 ^ 11`: one function vanishes on all points.  If `C` has no word of
  weight 1 or 2 (patterns 2, 3), the balls of radius 1 around the words are disjoint
  (`sphere_packing`), so `2 ^ 11 (k + 1) ≤ 2 ^ k`, which forces `k = 15` and a perfect code;
  then every pair of positions lies in a word of weight 3 and the words separate all
  positions, so the labels are distinct (pattern 5).
* `|K| = 1`, `|C| = 2 ^ 12`: if three positions are pairwise congruent modulo `C`, two words
  of weight 2 with a common position give pattern 4.  Otherwise every word is `u + unit e`
  for at most two pairs `(u, e)`, so `2 ^ 12 k ≤ 2 · 2 ^ k`, which forces `k = 15`; then every
  word is of this form, `C` contains a word of weight 1 and a disjoint word of weight 2, and
  the words separate all positions (pattern 6).
The reviewer's proof uses a parity-check matrix and the Hamming and simplex codes; the
counting above replaces them and needs no duality. -/
theorem evaluation_code_lemma (hk1 : 1 ≤ k) (hk : k ≤ 15) (lam : Fin k → Fin 11 → ZMod 2) :
    ∃ (a₁ a₂ : Fin 11 → ZMod 2) (c₁ c₂ : ZMod 2), a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂ ∧
      FlatPattern (fun e => (aff a₁ c₁ (lam e), aff a₂ c₂ (lam e))) lam := by
  obtain ⟨f₁, f₂, g1, g2, g12, S₁, S₂, h1, h2, hshape⟩ := exists_word_shape lam hk1 hk
  have hfun : (fun e => (aff f₁.1 f₁.2 (lam e), aff f₂.1 f₂.2 (lam e)))
      = fun e => ((ind S₁ e, ind S₂ e) : ZMod 2 × ZMod 2) := by
    funext e
    rw [← h1, ← h2]
    rfl
  refine ⟨f₁.1, f₂.1, f₁.2, f₂.2, g1, g2, g12, ?_⟩
  rw [hfun]
  refine flatPattern_of_shape lam hk hshape fun x y hxy => ?_
  rw [← h1, ← h2]
  exact Prod.ext (ev_congr_label lam f₁ hxy) (ev_congr_label lam f₂ hxy)

end Eval

/-! ### The theorem of section C.3, in terms of the rows of the primary class -/

section RowForm

variable [Fintype τ] [DecidableEq τ]

/-- A tuple of events with prescribed row multiplicities: `m t` events in row `t`. -/
theorem exists_enumeration (m : τ → ℕ) :
    ∃ ev : Fin (∑ t, m t) → τ, ∀ t, (univ.filter fun i => ev i = t).card = m t := by
  classical
  have hcard : Fintype.card (Σ t : τ, Fin (m t)) = ∑ t, m t := by simp
  obtain ⟨e⟩ : Nonempty ((Σ t : τ, Fin (m t)) ≃ Fin (∑ t, m t)) :=
    ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨fun i => (e.symm i).1, fun t => ?_⟩
  have h1 : (univ.filter fun i : Fin (∑ t, m t) => (e.symm i).1 = t)
      = (univ.filter fun x : Σ t : τ, Fin (m t) => x.1 = t).map e.toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  have h2 : (univ.filter fun x : Σ t : τ, Fin (m t) => x.1 = t)
      = (univ : Finset (Fin (m t))).map (Function.Embedding.sigmaMk t) := by
    ext ⟨t', j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.sigmaMk_apply]
    constructor
    · rintro rfl
      exact ⟨j, rfl⟩
    · rintro ⟨a, h⟩
      exact (congrArg Sigma.fst h).symm
  rw [h1, Finset.card_map, h2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Theorem of section C.3 ("T21-6"), row form: C21-R6 composed with C21-R7.**
Let the primary rows `prim t` partition the qubits, let the row labels `lam t ∈ F₂¹¹` be
pairwise different (C21-R5 (a)), and let `L` be a nonempty set of at most 30 qubits meeting
every primary row evenly.  Then there are affine functions `f₁`, `f₂` with independent
gradients such that, with `coset t = (f₁ (lam t), f₂ (lam t))`, `m t = |L ∩ row t| / 2` the
number of events in row `t`, `out` the occupied rows outside the main flat and `main` the
number of occupied rows of the main flat, one of the following holds (table of C.3):
* `zero`: no outside event, `main ≤ 15`;
* `one`: one outside event, `main ≤ 14`;
* `two`: two outside events, in the same coset, `main ≤ 13`;
* three outside events in three different cosets, and `main ≤ 11` (`small_distinct`) or
  `main ≤ 12` with at most 2 qubits on every row (`large_triples` (D));
* (M): three outside events in three different rows of one coset, `main ≤ 12`, at most 2
  qubits on every row;
* (S): three outside events in three different rows, two in one coset and one in another,
  `main ≤ 12`, at most 2 qubits on every row.
The translate to a stored plane representative is C21-R8 (`pattern_shift`), the block inside
the main flat is C21-R9. -/
theorem flat_cover_complete (prim : τ → Finset Q) (hpart : ∀ q, ∃! t, q ∈ prim t)
    (lam : τ → Fin 11 → ZMod 2) (hlam : Function.Injective lam) (L : Finset Q)
    (hL : ∀ t, Even (L ∩ prim t).card) (hne : L.Nonempty) (hW : L.card ≤ 30) :
    ∃ (a₁ a₂ : Fin 11 → ZMod 2) (c₁ c₂ : ZMod 2), a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂ ∧
      ∃ (coset : τ → ZMod 2 × ZMod 2) (m : τ → ℕ) (out : Finset τ) (main : ℕ),
        (∀ t, coset t = (aff a₁ c₁ (lam t), aff a₂ c₂ (lam t))) ∧
        (∀ t, m t = (L ∩ prim t).card / 2) ∧
        out = (univ.filter fun t => coset t ≠ 0 ∧ 0 < m t) ∧
        main = (univ.filter fun t => coset t = 0 ∧ 0 < m t).card ∧
        ((out = ∅ ∧ main ≤ 15) ∨
         (∑ t ∈ out, m t = 1 ∧ main ≤ 14) ∨
         (∑ t ∈ out, m t = 2 ∧ (∀ t ∈ out, ∀ t' ∈ out, coset t = coset t') ∧ main ≤ 13) ∨
         (out.card = 3 ∧ ∑ t ∈ out, m t = 3 ∧
            (∀ t ∈ out, ∀ t' ∈ out, coset t = coset t' → t = t') ∧
            (main ≤ 11 ∨ (main ≤ 12 ∧ ∀ t, (L ∩ prim t).card ≤ 2))) ∨
         (out.card = 3 ∧ ∑ t ∈ out, m t = 3 ∧
            (∀ t ∈ out, ∀ t' ∈ out, coset t = coset t') ∧ main ≤ 12 ∧
            ∀ t, (L ∩ prim t).card ≤ 2) ∨
         (∑ t ∈ out, m t = 3 ∧
            (∃ t₀ t₁ t₂ : τ, t₀ ≠ t₁ ∧ t₀ ≠ t₂ ∧ t₁ ≠ t₂ ∧ out = {t₀, t₁, t₂} ∧
              coset t₁ = coset t₂ ∧ coset t₀ ≠ coset t₁) ∧ main ≤ 12 ∧
            ∀ t, (L ∩ prim t).card ≤ 2)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : τ → ℕ, ∀ t, m t = (L ∩ prim t).card / 2 := ⟨_, fun _ => rfl⟩
  have hm2 : ∀ t, 2 * m t = (L ∩ prim t).card := by
    intro t
    obtain ⟨a, ha⟩ := hL t
    rw [hm]
    omega
  have hsum : 2 * ∑ t, m t = L.card := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun t _ => hm2 t), sum_card_inter_prim prim hpart L]
  have hK1 : 1 ≤ ∑ t, m t := by
    have h0 := Finset.card_pos.2 hne
    omega
  have hK15 : ∑ t, m t ≤ 15 := by omega
  obtain ⟨ev, hev⟩ := exists_enumeration m
  obtain ⟨a₁, a₂, c₁, c₂, g1, g2, g12, hpat⟩ :=
    evaluation_code_lemma hK1 hK15 (fun i => lam (ev i))
  obtain ⟨coset, hcoset⟩ : ∃ coset : τ → ZMod 2 × ZMod 2,
      ∀ t, coset t = (aff a₁ c₁ (lam t), aff a₂ c₂ (lam t)) := ⟨_, fun _ => rfl⟩
  refine ⟨a₁, a₂, c₁, c₂, g1, g2, g12, coset, m, _, _, hcoset, hm, rfl, rfl, ?_⟩
  have hc : (fun e => (aff a₁ c₁ (lam (ev e)), aff a₂ c₂ (lam (ev e))))
      = fun e => coset (ev e) := by
    funext e
    rw [hcoset]
  rw [hc] at hpat
  simp only [FlatPattern] at hpat
  obtain ⟨Out, hOut⟩ : ∃ Out : Finset (Fin (∑ t, m t)),
      Out = univ.filter fun e => coset (ev e) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset (Fin (∑ t, m t)),
      Zs = univ.filter fun e => coset (ev e) = 0 := ⟨_, rfl⟩
  rw [← hOut, ← hZs] at hpat
  have hpos : ∀ t, 0 < m t ↔ ∃ i, ev i = t := by
    intro t
    rw [← hev t, Finset.card_pos]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hOutRows : (univ.filter fun t => coset t ≠ 0 ∧ 0 < m t) = Out.image ev := by
    ext t
    rw [hOut]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := (hpos t).1 h2
      exact ⟨i, by rw [hi]; exact h1, hi⟩
    · rintro ⟨i, h1, hi⟩
      rw [hi] at h1
      exact ⟨h1, (hpos t).2 ⟨i, hi⟩⟩
  have hMainRows : (univ.filter fun t => coset t = 0 ∧ 0 < m t) = Zs.image ev := by
    ext t
    rw [hZs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := (hpos t).1 h2
      exact ⟨i, by rw [hi]; exact h1, hi⟩
    · rintro ⟨i, h1, hi⟩
      rw [hi] at h1
      exact ⟨h1, (hpos t).2 ⟨i, hi⟩⟩
  have hZO : Zs.card + Out.card = ∑ t, m t := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (∑ t, m t))))
      (fun e => coset (ev e) = 0)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [hZs, hOut]
    exact h
  have hSum : ∑ t ∈ Out.image ev, m t = Out.card := by
    rw [Finset.card_eq_sum_card_image ev Out]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← hev t]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.1 ht
      rw [hOut, Finset.mem_filter] at hj
      refine ⟨?_, hi⟩
      rw [hOut, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hi, ← hjt]
      exact hj.2
    · exact fun hi => hi.2
  have hMainLe : (Zs.image ev).card ≤ Zs.card := Finset.card_image_le
  have hrows : Function.Injective (fun i => lam (ev i)) → ∀ t, (L ∩ prim t).card ≤ 2 := by
    intro hinj t
    have hevinj : Function.Injective ev := fun i j hij => hinj (congrArg lam hij)
    have h1 : m t ≤ 1 := by
      rw [← hev t, Finset.card_le_one]
      intro i hi j hj
      exact hevinj ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have h2 := hm2 t
    omega
  rw [hOutRows, hMainRows, hSum]
  rcases hpat with h1 | h2 | ⟨h3, h3'⟩ | ⟨h4, h4', h4''⟩ | ⟨h5a, h5b, h5c, h5d⟩ |
    ⟨h6a, h6b, e₀, e₁, e₂, n01, n02, n12, h6c, h6d, h6e⟩
  · left
    rw [h1] at hZO ⊢
    exact ⟨Finset.image_empty _, by omega⟩
  · exact Or.inr (Or.inl ⟨h2, by omega⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨h3, ?_, by omega⟩))
    intro t ht t' ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht'
    exact h3' i hi j hj
  · have hinjOn : Set.InjOn ev (Out : Set (Fin (∑ t, m t))) := by
      intro i hi j hj hij
      exact h4' i hi j hj (by rw [hij])
    refine Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [Finset.card_image_of_injOn hinjOn]; exact h4, h4, ?_, ?_⟩)))
    · intro t ht t' ht' htt
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht'
      rw [h4' i hi j hj htt]
    · rcases h4'' with hz | ⟨-, himg⟩ | ⟨-, hinj⟩
      · exact Or.inl (by omega)
      · left
        have h7 : (Zs.image fun i => lam (ev i)) = (Zs.image ev).image lam := by
          rw [Finset.image_image]
          rfl
        rw [h7, Finset.card_image_of_injective _ hlam] at himg
        exact himg
      · exact Or.inr ⟨by omega, hrows hinj⟩
  · have hevinj : Function.Injective ev := fun i j hij => h5b (congrArg lam hij)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by rw [Finset.card_image_of_injective _ hevinj]; exact h5c, h5c, ?_, by omega,
        hrows h5b⟩))))
    intro t ht t' ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht'
    exact h5d i hi j hj
  · have hevinj : Function.Injective ev := fun i j hij => h6b (congrArg lam hij)
    have hc3 : Out.card = 3 := by
      rw [h6c]
      exact Finset.card_eq_three.2 ⟨e₀, e₁, e₂, n01, n02, n12, rfl⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hc3, ⟨ev e₀, ev e₁, ev e₂, fun h => n01 (hevinj h), fun h => n02 (hevinj h),
        fun h => n12 (hevinj h), ?_, h6d, h6e⟩, by omega, hrows h6b⟩))))
    rw [h6c, Finset.image_insert, Finset.image_insert, Finset.image_singleton]

end RowForm

end QEDVerify.Code21

#print axioms QEDVerify.Code21.exists_isEventPairing
#print axioms QEDVerify.Code21.two_mul_card_eventsIn
#print axioms QEDVerify.Code21.card_eventsIn_le_one_iff
#print axioms QEDVerify.Code21.sum_card_inter_prim
#print axioms QEDVerify.Code21.events_eq_or_disjoint
#print axioms QEDVerify.Code21.card_inter_shift
#print axioms QEDVerify.Code21.evMult_shift
#print axioms QEDVerify.Code21.pattern_shift
#print axioms QEDVerify.Code21.cover_of_exact
#print axioms QEDVerify.Code21.cover_of_halves
#print axioms QEDVerify.Code21.cover_of_verifier
#print axioms QEDVerify.Code21.pair_group_cover
#print axioms QEDVerify.Code21.rho_eq_zero_iff
#print axioms QEDVerify.Code21.solutions_eq
#print axioms QEDVerify.Code21.exact_matching
#print axioms QEDVerify.Code21.frozen_coord
#print axioms QEDVerify.Code21.frozen_weight_le
#print axioms QEDVerify.Code21.frozen_row_le_two
#print axioms QEDVerify.Code21.perfect_of_sphere
#print axioms QEDVerify.Code21.hasTriple_of_card
#print axioms QEDVerify.Code21.surj_of_no_triple
#print axioms QEDVerify.Code21.exists_word_shape
#print axioms QEDVerify.Code21.evaluation_code_lemma
#print axioms QEDVerify.Code21.flat_cover_complete
