/-
Code-specific pruning rules of the "short polygon / Moore bound" searches
(code6 `cycles.cpp`, code10 `search.cpp`; rule catalogue `verification/rules/BY_CODE.md`,
rule IDs `C6-R1 … C6-R17`, `C10-R1 … C10-R18`).

Everything in this file is proved (no `sorry`, no axioms beyond Lean's three standard ones;
see the `#print axioms` block at the end).  Rules that are already theorems of the shared
library (`QEDVerify.Minimality`, `Cuts`, `Symmetry`, `Moore`) are not repeated.
See `verification/rules/RULES.md` for the corresponding theorems.

Setting.  `Q` is the set of qubits, `rows : ι → Finset Q` the syndrome rows ("checks") of
the sector that is searched, so the zero-syndrome space is `kerOf rows`.  A set of qubits `L`
"has zero syndrome" when `(L ∩ rows i).card` is even for every `i` (`mem_kerOf_iff`).
H2 is `(univ.filter fun i => q ∈ rows i).card = 3` (often only `≥ 3`, or `≥ d + 1`, is
needed), H3 is `SquareFree rows`.  A polygon inside `L` is a cycle of `tanner rows L`, the
Tanner graph restricted to the qubits of `L`; `HasPolygon rows L k` says that one with at
most `k` qubits exists.

Contents, in the order of the file.
* parity of a set on a row; sums of rows are checks;
* C6-R2 / C10-R2   `isCheck_ones_of_odd_cover`, `isCheck_ones_of_partition`;
* C6-R6 / C10-R5   `monotone_majority`, `eq_zero_of_forbidden`;
* C6-R14 / C10-R13 `card_odd_checks_le`, `card_add_card_odd_class_le`;
* C6-R4, C6-R5 / C10-R4  `isAut_of_mapsRows`, `excluded_of_row_exchange`, `shift_lt_iff`;
* Tanner graph, polygons, size of a polygon (`two_mul_card_qubitsOf`);
* C6-R8 / C10-R7   `exists_isPairing`, `pairGraph`, `pairGraph_degree`;
* C6-R10 / C10-R9  `exists_tanner_cycle_of_pairGraph_cycle`;
* C6-R9 / C10-R8   `hasPolygon_of_card_lt_odd`, `…_even` (any column degree), cubic and
                   quartic closed forms, `hasPolygon_of_card_lt_mooreCubic`,
                   `hasPolygon_table`, `code6_cutoff40`, `code10_cutoff30`;
* C6-R11 / C10-R10 `chordless_of_shortest`, `Chordless.card_inter_le_two`;
* C6-R15 / C10-R14 `hasPolygon_of_new_qubit`, `not_mem_of_makesShortCycle`;
* C10-R17          `card_ge_28_of_four_hits`, `card_ge_39_of_four_hits`,
                   `card_ge_60_of_four_hits`, `card_inter_row_le_two`, `not_mem_of_third_hit`;
* C6-R16, C6-R17 / C10-R15, C10-R16  `Clean`, `Clean.cut`, `Packed`, `Packed.card_le`,
                   `Packed.add_row`, `Packed.add_clean`;
* C10-R18          `Packed.child_budget`, `child_budget_rows`;
* C6-R5, C6-R12 / C10-R4, C10-R11  `exists_cycle_of_permutesRows`, `hasPolygon_map_iff`,
                   `exists_lexMin_rooted` (the root composed with the lexicographic minimum,
                   an instance of the shared `exists_lexMin_normalized`), `return_arc`,
                   `exists_shift_iterate_anchor`;
* C6-R1 / C10-R1   `squareFree_of_union_card` (the H3 test of the scripts);
* C6-R3 / C10-R3   `lowest_coord_mem_pivots`, `rowspace_test`;
* the tools "Lemma W" and "Lemma T" of the catalogue (`exists_cycle_of_nonbacktracking`,
  `exists_cycle_of_locally_injective`; not used by the proofs above);
* C6-R12 / C10-R11 a Lean model of the recursion `polygons` (`Reach`, `Emitted`),
                   `polygon_emitted`, the bridge `exists_isPolygon_of_chordless_cycle`, and
                   `roots_complete_of_model`, which discharges the hypothesis `hRoots` of
                   `exists_lexMin_rooted` for the model.
-/
import QEDVerify

set_option linter.unusedSectionVars false

namespace QEDVerify.Code06

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {ι : Type*}

/-! ### Parity of a set on a row -/

theorem supp_indicator (s : Finset Q) : supp (indicator s) = s := by
  ext q
  simp [indicator]

theorem indicator_ne_zero {s : Finset Q} {q : Q} : indicator s q ≠ 0 ↔ q ∈ s := by
  unfold indicator
  split_ifs with h <;> simp [h]

theorem sum_indicator (P s : Finset Q) :
    ∑ q ∈ P, indicator s q = ((P ∩ s).card : ZMod 2) := by
  unfold indicator
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

theorem parityOn_eq_card (s : Finset Q) (v : Q → ZMod 2) :
    parityOn s v = ((supp v ∩ s).card : ZMod 2) := by
  unfold parityOn
  have h : ∀ q ∈ s, v q = if q ∈ supp v then 1 else 0 := by
    intro q _
    by_cases hq : q ∈ supp v
    · simp only [hq, ↓reduceIte]; exact zmod2_ne_zero.1 (mem_supp.1 hq)
    · simp only [hq, ↓reduceIte]; exact not_not.1 (fun h => hq (mem_supp.2 h))
  rw [Finset.sum_congr rfl h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

/-- A vector has zero syndrome iff its support meets every row in an even number of qubits. -/
theorem mem_kerOf_iff (rows : ι → Finset Q) (v : Q → ZMod 2) :
    v ∈ kerOf rows ↔ ∀ i, Even (supp v ∩ rows i).card := by
  constructor
  · intro h i
    have := h i
    rw [parityOn_eq_card] at this
    exact ZMod.natCast_eq_zero_iff_even.1 this
  · intro h i
    show parityOn (rows i) v = 0
    rw [parityOn_eq_card]
    exact ZMod.natCast_eq_zero_iff_even.2 (h i)

theorem parityOn_indicator_comm (s t : Finset Q) :
    parityOn s (indicator t) = parityOn t (indicator s) := by
  rw [parityOn_eq_card, parityOn_eq_card, supp_indicator, supp_indicator, Finset.inter_comm]

/-! ### Sums of checks -/

theorem isCheck_zero (K : Submodule (ZMod 2) (Q → ZMod 2)) : IsCheck K (0 : Q → ZMod 2) := by
  intro w _
  simp [dot]

theorem isCheck_sum {K : Submodule (ZMod 2) (Q → ZMod 2)} {α : Type*} (s : Finset α)
    (f : α → Q → ZMod 2) (h : ∀ a ∈ s, IsCheck K (f a)) : IsCheck K (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCheck_zero K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isCheck_mono {K K' : Submodule (ZMod 2) (Q → ZMod 2)} {r : Q → ZMod 2}
    (hr : IsCheck K' r) (h : K ≤ K') : IsCheck K r := fun w hw => hr w (h hw)

/-! ### C6-R2 / C10-R2: when is the all-ones vector a check? -/

/-- **C6-R2, C10-R2 (hypothesis of the shared `even_wt_of_ones_check`).**  If a set `I` of
rows covers every qubit an odd number of times, the all-ones vector is a sum of rows, hence a
check.  `I = univ` with odd column degree is H2 (`prep_cert.py:36`, `record.py:11-15`); `I` =
one class of rows that partitions the qubits is H7 of code10 (`prepare.py:41-42`). -/
theorem isCheck_ones_of_odd_cover (rows : ι → Finset Q) (I : Finset ι)
    (hI : ∀ q, Odd (I.filter fun i => q ∈ rows i).card) :
    IsCheck (kerOf rows) (fun _ => 1) := by
  have h : (fun _ : Q => (1 : ZMod 2)) = ∑ i ∈ I, indicator (rows i) := by
    funext q
    rw [Finset.sum_apply]
    unfold indicator
    rw [Finset.sum_boole]
    exact (ZMod.natCast_eq_one_iff_odd.2 (hI q)).symm
  rw [h]
  exact isCheck_sum I _ fun i _ => isCheck_indicator_kerOf rows i

/-- **C10-R2.**  One class of rows containing every qubit exactly once makes the all-ones
vector a check. -/
theorem isCheck_ones_of_partition (rows : ι → Finset Q) (I : Finset ι)
    (hI : ∀ q, ∃! i, i ∈ I ∧ q ∈ rows i) : IsCheck (kerOf rows) (fun _ => 1) := by
  apply isCheck_ones_of_odd_cover rows I
  intro q
  obtain ⟨i, ⟨hi, hqi⟩, huniq⟩ := hI q
  have h : (I.filter fun i => q ∈ rows i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hj; exact huniq j hj
    · rintro rfl; exact ⟨hi, hqi⟩
  rw [h]
  simp

/-- **C6-R2.**  Odd column degree: every zero-syndrome vector has even weight. -/
theorem even_wt_of_odd_degree [Fintype ι] (rows : ι → Finset Q)
    (hdeg : ∀ q, Odd (univ.filter fun i => q ∈ rows i).card) {v : Q → ZMod 2}
    (hv : v ∈ kerOf rows) : Even (wt v) :=
  even_wt_of_ones_check (isCheck_ones_of_odd_cover rows univ hdeg) hv

/-! ### C6-R6 / C10-R5: the monotone form of the stabilizer-majority and tie rules -/

/-- **C6-R6, C10-R5 (monotone form, "T1").**  Let `v` minimise (weight, weight on `B`) among
the logicals and let `g` be a stabilizer.  Any set `u` of qubits of `v` inside `g` has at most
half the weight of `g`, and if it has exactly half then at most half of `g ∩ B` lies in `u`.
In the programs `g` is one generator row (`wt g = 6` resp. `10`), `B = H` is the first half,
`u` the selected qubits of the row. -/
theorem monotone_majority {C : Sector Q} {B : Finset Q} {v g : Q → ZMod 2}
    (hv : C.IsCostMin (Sector.lexCost (Sector.blockWt B)) v) (hg : g ∈ C.S) {u : Finset Q}
    (hu : u ⊆ supp v ∩ supp g) :
    2 * u.card ≤ wt g ∧ (2 * u.card = wt g → 2 * (u ∩ B).card ≤ Sector.blockWt B g) := by
  have h1 := hv.isMinLogical.two_mul_inter_le hg
  have h2 := Finset.card_le_card hu
  refine ⟨by omega, fun h => ?_⟩
  have h3 : u = supp v ∩ supp g := Finset.eq_of_subset_of_card_le hu (by omega)
  have h4 := hv.block_tie hg (by rw [← h3]; exact h)
  rw [← h3] at h4
  exact h4

/-- **C6-R6, C10-R5 (`blockRule`, `ban`, root admission).**  If the partial support `s` lies
in the least-cost logical `v` and adding the qubit `q` of the generator `g` produces a
forbidden pattern on `g` (more than half of `g`, or exactly half with more than half of
`g ∩ B`), then `q` is not in `v`.  This is the test `cycles.cpp:48` / `search.cpp:47`; applied
to the qubits of a root one by one it is root admission (`cycles.cpp:299`). -/
theorem eq_zero_of_forbidden {C : Sector Q} {B : Finset Q} {v g : Q → ZMod 2}
    (hv : C.IsCostMin (Sector.lexCost (Sector.blockWt B)) v) (hg : g ∈ C.S) {s : Finset Q}
    (hs : s ⊆ supp v) {q : Q} (hqg : q ∈ supp g)
    (hforb : wt g < 2 * (insert q (s ∩ supp g)).card ∨
      (2 * (insert q (s ∩ supp g)).card = wt g ∧
        Sector.blockWt B g < 2 * (insert q (s ∩ supp g) ∩ B).card)) : v q = 0 := by
  by_contra hq
  have hsub : insert q (s ∩ supp g) ⊆ supp v ∩ supp g := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_inter.2 ⟨mem_supp.2 hq, hqg⟩
    · exact Finset.mem_inter.2 ⟨hs (Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hx).2⟩
  obtain ⟨h1, h2⟩ := monotone_majority hv hg hsub
  rcases hforb with h | ⟨h, h'⟩
  · omega
  · have := h2 h
    omega

/-! ### C6-R14 / C10-R13: counting prunes -/

/-- **C6-R14(a).**  If every qubit lies on at most `d` rows, a partial support `P` of a
zero-syndrome vector `v` has at most `d * (wt v - |P|)` odd rows (`cycles.cpp:271-273`,
`|odd| > 3 * left` prunes). -/
theorem card_odd_checks_le [Fintype ι] (rows : ι → Finset Q) {v : Q → ZMod 2}
    (hv : v ∈ kerOf rows) {P : Finset Q} (hP : P ⊆ supp v) {d : ℕ}
    (hdeg : ∀ q, (univ.filter fun i => q ∈ rows i).card ≤ d) :
    (univ.filter fun i => Odd (P ∩ rows i).card).card ≤ d * (wt v - P.card) := by
  classical
  have hsub : (univ.filter fun i => Odd (P ∩ rows i).card) ⊆
      (supp v \ P).biUnion fun q => univ.filter fun i => q ∈ rows i := by
    intro i hi
    have hodd : ∑ q ∈ P, indicator (rows i) q = 1 := by
      rw [sum_indicator]
      exact ZMod.natCast_eq_one_iff_odd.2 (Finset.mem_filter.1 hi).2
    obtain ⟨q, hqP, hqr, hqv⟩ :=
      exists_new_qubit_of_odd_check hv (isCheck_indicator_kerOf rows i) hP hodd
    refine Finset.mem_biUnion.2 ⟨q, Finset.mem_sdiff.2 ⟨mem_supp.2 hqv, hqP⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, indicator_ne_zero.1 hqr⟩
  calc (univ.filter fun i => Odd (P ∩ rows i).card).card
      ≤ ((supp v \ P).biUnion fun q => univ.filter fun i => q ∈ rows i).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ supp v \ P, (univ.filter fun i => q ∈ rows i).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ supp v \ P, d := Finset.sum_le_sum fun q _ => hdeg q
    _ = d * (wt v - P.card) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hP]
        unfold wt
        ring

/-- **C10-R13 (class-count prune).**  If the rows in `I` are odd on the partial support `P`
and pairwise disjoint outside `P` (in code10: the odd rows of one of the three classes of
pairwise disjoint rows, H7), then `v` has at least `|I|` further qubits
(`search.cpp:219-220`). -/
theorem card_add_card_odd_class_le (rows : ι → Finset Q) {v : Q → ZMod 2}
    (hv : v ∈ kerOf rows) {P : Finset Q} (hP : P ⊆ supp v) (I : Finset ι)
    (hodd : ∀ i ∈ I, Odd (P ∩ rows i).card)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ q, q ∈ rows i → q ∈ rows j → q ∈ P) :
    P.card + I.card ≤ wt v := by
  have h := card_add_card_le_wt_of_disjoint_odd_cuts hv (ι := {i // i ∈ I})
    (fun i => indicator (rows i.1)) (fun i => isCheck_indicator_kerOf rows i.1)
    (P := P) (E := ∅) hP (by simp)
    (fun i => by rw [sum_indicator]; exact ZMod.natCast_eq_one_iff_odd.2 (hodd i.1 i.2))
    (by
      intro i j hij q hqP _ hqi
      by_contra hqj
      exact hqP (hdisj i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) q
        (indicator_ne_zero.1 hqi) (indicator_ne_zero.1 hqj)))
  simpa using h

/-! ### C6-R4, C6-R5 / C10-R4: symmetries given by their action on the rows -/

theorem permute_indicator (σ : Equiv.Perm Q) (s : Finset Q) :
    permute σ (indicator s) = indicator (s.map σ.toEmbedding) := by
  funext q
  simp only [permute, indicator, Finset.mem_map_equiv]

theorem parityOn_map_permute (σ : Equiv.Perm Q) (s : Finset Q) (v : Q → ZMod 2) :
    parityOn (s.map σ.toEmbedding) (permute σ v) = parityOn s v := by
  unfold parityOn
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun q _ => permute_apply σ v q

theorem map_symm_map (σ : Equiv.Perm Q) (s : Finset Q) :
    (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
  ext q
  simp [Finset.mem_map_equiv]

/-- `σ` carries the family of rows `H'` onto the family of rows `H`, as sets of rows.  This is
what the scripts test (`prep_cert.py:17-20`, `record.py:9-10`: equality of the sets of sorted
rows). -/
def MapsRows {κ κ' : Type*} (σ : Equiv.Perm Q) (H' : κ' → Finset Q) (H : κ → Finset Q) : Prop :=
  (∀ k, ∃ i, H i = (H' k).map σ.toEmbedding) ∧ (∀ i, ∃ k, H i = (H' k).map σ.toEmbedding)

theorem permute_mem_kerOf_iff {κ κ' : Type*} {σ : Equiv.Perm Q} {H' : κ' → Finset Q}
    {H : κ → Finset Q} (h : MapsRows σ H' H) (v : Q → ZMod 2) :
    permute σ v ∈ kerOf H ↔ v ∈ kerOf H' := by
  constructor
  · intro hv k
    obtain ⟨i, hi⟩ := h.1 k
    have := hv i
    rw [hi, parityOn_map_permute] at this
    exact this
  · intro hv i
    obtain ⟨k, hk⟩ := h.2 i
    show parityOn (H i) (permute σ v) = 0
    rw [hk, parityOn_map_permute]
    exact hv k

theorem permute_mem_rowSpace {κ κ' : Type*} {σ : Equiv.Perm Q} {H' : κ' → Finset Q}
    {H : κ → Finset Q} (h : ∀ k, ∃ i, H i = (H' k).map σ.toEmbedding) {v : Q → ZMod 2}
    (hv : v ∈ rowSpace H') : permute σ v ∈ rowSpace H := by
  unfold rowSpace at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨i, hi⟩ := h k
    rw [permute_indicator, ← hi]
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    have h0 : permute σ (0 : Q → ZMod 2) = 0 := by funext q; rfl
    rw [h0]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : permute σ (x + y) = permute σ x + permute σ y := by funext q; rfl
    rw [h0]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h0 : permute σ (a • x) = a • permute σ x := by funext q; rfl
    rw [h0]
    exact Submodule.smul_mem _ a hx

theorem permute_mem_rowSpace_iff {κ κ' : Type*} {σ : Equiv.Perm Q} {H' : κ' → Finset Q}
    {H : κ → Finset Q} (h : MapsRows σ H' H) (v : Q → ZMod 2) :
    permute σ v ∈ rowSpace H ↔ v ∈ rowSpace H' := by
  constructor
  · intro hv
    have h1 : ∀ i, ∃ k, H' k = (H i).map σ.symm.toEmbedding := by
      intro i
      obtain ⟨k, hk⟩ := h.2 i
      exact ⟨k, by rw [hk, map_symm_map]⟩
    have h2 := permute_mem_rowSpace h1 hv
    rwa [permute_symm_permute] at h2
  · exact permute_mem_rowSpace h.1

/-- **C6-R5 / C10-R4 (H4 gives a symmetry).**  A qubit permutation that maps the set of
syndrome rows onto itself and the set of generator rows onto itself is a symmetry of the
sector: this supplies hypothesis `hG` of the shared `exists_lexMin_normalized`. -/
theorem isAut_of_mapsRows {κ κ' : Type*} (hx : κ → Finset Q) (hz : κ' → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0) (σ : Equiv.Perm Q)
    (h1 : MapsRows σ hx hx) (h2 : MapsRows σ hz hz) :
    (Sector.ofChecks hx hz comm).IsAut σ :=
  ⟨fun v => permute_mem_kerOf_iff h1 v, fun v => permute_mem_rowSpace_iff h2 v⟩

/-- **C6-R4 (hypotheses of the shared `Excluded.of_exchange` from the row test of
`record.py:8-10`).**  If `π` maps the rows of `hx` onto the rows of `hz` and the rows of `hz`
onto the rows of `hx`, an exclusion for the sector with syndrome rows `hx` holds for the
sector with syndrome rows `hz`. -/
theorem excluded_of_row_exchange {κ κ' : Type*} (hx : κ → Finset Q) (hz : κ' → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0) (π : Equiv.Perm Q)
    (h1 : MapsRows π hx hz) (h2 : MapsRows π hz hx) {W : ℕ}
    (h : (Sector.ofChecks hx hz comm).Excluded W) :
    (Sector.ofChecks hz hx
      (fun k i => by rw [parityOn_indicator_comm]; exact comm i k)).Excluded W :=
  Sector.Excluded.of_exchange π (fun v => permute_mem_kerOf_iff h1 v)
    (fun v => permute_mem_rowSpace_iff h2 v) h

/-- The shift of the two programs on qubit labels (`prep_cert.py:14`, `prepare.py`):
fibres are the blocks `[f m, (f + 1) m)`, and the residue inside the fibre is advanced by one. -/
def shift (m q : ℕ) : ℕ := q / m * m + (q + 1) % m

/-- **C6-R5 / C10-R4 (the shift preserves the first half).**  If the fibre length `m` divides
`h` (the scripts only try `m ∣ n / 2`), the shift maps `{q < h}` to itself.  This is the side
condition `hB` of the shared `blockWt_permute`, i.e. `hρ` of `exists_lexMin_normalized` with
`ρ = blockWt H`. -/
theorem shift_lt_iff {m h : ℕ} (hm : 0 < m) (hdvd : m ∣ h) (q : ℕ) :
    shift m q < h ↔ q < h := by
  obtain ⟨k, rfl⟩ := hdvd
  have h1 : shift m q / m = q / m := by
    unfold shift
    rw [Nat.mul_comm (q / m) m, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm),
      add_zero]
  rw [Nat.mul_comm m k, ← Nat.div_lt_iff_lt_mul hm, ← Nat.div_lt_iff_lt_mul hm, h1]

/-! ### Tanner graph and polygons -/

/-- The Tanner graph of the rows restricted to the qubits of `L`: the bipartite graph on
qubits (`Sum.inl q`) and rows (`Sum.inr i`) in which a qubit `q ∈ L` is joined to the rows
containing it.  A *polygon inside `L`* (rule catalogue, section 2) is a cycle of this graph:
a closed walk without repeated vertices, alternately qubits of `L` and rows, consecutive
ones incident.  Its size, the number of its qubits, is half its length
(`two_mul_card_qubitsOf`). -/
def tanner (rows : ι → Finset Q) (L : Finset Q) : SimpleGraph (Q ⊕ ι) where
  Adj a b :=
    match a, b with
    | Sum.inl q, Sum.inr i => q ∈ L ∧ q ∈ rows i
    | Sum.inr i, Sum.inl q => q ∈ L ∧ q ∈ rows i
    | _, _ => False
  symm := ⟨by
    rintro (q | i) (q' | i') h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (q | i) h
    · exact h
    · exact h⟩

section TannerBasics

variable {rows : ι → Finset Q} {L : Finset Q}

@[simp] theorem tanner_adj_inl_inr {q : Q} {i : ι} :
    (tanner rows L).Adj (Sum.inl q) (Sum.inr i) ↔ q ∈ L ∧ q ∈ rows i := Iff.rfl

@[simp] theorem tanner_adj_inr_inl {q : Q} {i : ι} :
    (tanner rows L).Adj (Sum.inr i) (Sum.inl q) ↔ q ∈ L ∧ q ∈ rows i := Iff.rfl

@[simp] theorem tanner_adj_inl_inl {q q' : Q} :
    ¬ (tanner rows L).Adj (Sum.inl q) (Sum.inl q') := fun h => h

@[simp] theorem tanner_adj_inr_inr {i i' : ι} :
    ¬ (tanner rows L).Adj (Sum.inr i) (Sum.inr i') := fun h => h

theorem tanner_mono (rows : ι → Finset Q) {L L' : Finset Q} (h : L ⊆ L') :
    tanner rows L ≤ tanner rows L' := by
  rintro (q | i) (q' | i') hab
  · exact hab
  · exact ⟨h hab.1, hab.2⟩
  · exact ⟨h hab.1, hab.2⟩
  · exact hab

theorem mem_of_tanner_adj_inl {y : Q ⊕ ι} {q : Q} (h : (tanner rows L).Adj y (Sum.inl q)) :
    q ∈ L := by
  rcases y with q' | i
  · exact absurd h tanner_adj_inl_inl
  · exact h.1

theorem exists_mem_of_tanner_adj_inr {y : Q ⊕ ι} {i : ι}
    (h : (tanner rows L).Adj y (Sum.inr i)) : ∃ q, q ∈ L ∧ q ∈ rows i := by
  rcases y with q | i'
  · exact ⟨q, h⟩
  · exact absurd h tanner_adj_inr_inr

/-- Along a walk of the Tanner graph qubits and rows alternate. -/
theorem two_mul_countP_isLeft_support {u v : Q ⊕ ι} (p : (tanner rows L).Walk u v) :
    2 * p.support.countP Sum.isLeft
      = p.length + (if u.isLeft then 1 else 0) + (if v.isLeft then 1 else 0) := by
  induction p with
  | @nil u => rcases u with q | i <;> simp
  | @cons u w v h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.countP_cons, SimpleGraph.Walk.length_cons]
    rcases u with q | i <;> rcases w with q' | i'
    · exact absurd h tanner_adj_inl_inl
    · simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      omega
    · simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      omega
    · exact absurd h tanner_adj_inr_inr

/-- The qubits on a walk of the Tanner graph. -/
def qubitsOf {u v : Q ⊕ ι} (p : (tanner rows L).Walk u v) : Finset Q :=
  (p.support.filterMap Sum.getLeft?).toFinset

theorem mem_qubitsOf {u v : Q ⊕ ι} {p : (tanner rows L).Walk u v} {q : Q} :
    q ∈ qubitsOf p ↔ Sum.inl q ∈ p.support := by
  simp [qubitsOf, List.mem_filterMap]

theorem length_filterMap_getLeft (l : List (Q ⊕ ι)) :
    (l.filterMap Sum.getLeft?).length = l.countP Sum.isLeft := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with q | i <;> simp [List.filterMap_cons, List.countP_cons, ih]

/-- **Size of a polygon.**  A cycle of the Tanner graph has twice as many vertices as
qubits: a polygon with `k` qubits is a cycle of length `2 k`. -/
theorem two_mul_card_qubitsOf {x : Q ⊕ ι} {c : (tanner rows L).Walk x x} (hc : c.IsCycle) :
    2 * (qubitsOf c).card = c.length := by
  have h1 : qubitsOf c = (c.support.tail.filterMap Sum.getLeft?).toFinset := by
    ext q
    rw [mem_qubitsOf]
    simp only [List.mem_toFinset, List.mem_filterMap, Sum.getLeft?_eq_some_iff]
    constructor
    · intro h
      refine ⟨Sum.inl q, ?_, rfl⟩
      rw [← c.cons_tail_support] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]; exact c.end_mem_tail_support hc.not_nil
      · exact h
    · rintro ⟨a, ha, rfl⟩
      exact List.mem_of_mem_tail ha
  have h2 : (c.support.tail.filterMap Sum.getLeft?).Nodup := by
    apply hc.support_nodup.filterMap
    intro a a' b hb hb'
    rw [Option.mem_def, Sum.getLeft?_eq_some_iff] at hb hb'
    rw [hb, hb']
  have h3 := two_mul_countP_isLeft_support c
  rw [← c.cons_tail_support, List.countP_cons] at h3
  rw [h1, List.toFinset_card_of_nodup h2, length_filterMap_getLeft]
  omega

/-- A vertex of a walk other than its start has a neighbour. -/
theorem eq_or_exists_adj_of_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {z : V} (hz : z ∈ p.support) : z = u ∨ ∃ y, G.Adj y z := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil] at hz
    exact Or.inl (List.mem_singleton.1 hz)
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.support_cons] at hz
    rcases List.mem_cons.1 hz with h | h
    · exact Or.inl h
    · rcases ih h with h' | h'
      · exact Or.inr ⟨a, h' ▸ hab⟩
      · exact Or.inr h'

/-- The qubits of a polygon inside `L` lie in `L`. -/
theorem mem_of_inl_mem_support_cycle {x : Q ⊕ ι} {c : (tanner rows L).Walk x x}
    (hc : c.IsCycle) {q : Q} (hq : Sum.inl q ∈ c.support) : q ∈ L := by
  classical
  have h1 : Sum.inl q ∈ (c.rotate (Sum.inl q) hq).support := SimpleGraph.Walk.start_mem_support _
  have hc' : (c.rotate (Sum.inl q) hq).IsCycle := hc.rotate hq
  have h2 := hc'.three_le_length
  have h3 := (c.rotate (Sum.inl q) hq).adj_getVert_succ (i := 0) (by omega)
  rw [SimpleGraph.Walk.getVert_zero] at h3
  exact mem_of_tanner_adj_inl h3.symm

/-- `HasPolygon rows L k`: some Tanner polygon inside `L` has at most `k` qubits, i.e. the
Tanner graph restricted to `L` has a cycle of length at most `2 k`.  In the notation of the
rule catalogue this is `k(L) ≤ k`; "`k(L) = g`" is rendered as `¬ HasPolygon rows L (g - 1)`
together with a polygon of size `g`. -/
def HasPolygon (rows : ι → Finset Q) (L : Finset Q) (k : ℕ) : Prop :=
  ∃ (x : Q ⊕ ι) (c : (tanner rows L).Walk x x), c.IsCycle ∧ c.length ≤ 2 * k

theorem HasPolygon.mono {L' : Finset Q} {k k' : ℕ} (h : HasPolygon rows L k) (hL : L ⊆ L')
    (hk : k ≤ k') : HasPolygon rows L' k' := by
  obtain ⟨x, c, hc, hl⟩ := h
  refine ⟨x, c.mapLe (tanner_mono rows hL), hc.mapLe _, ?_⟩
  rw [SimpleGraph.Walk.length_mapLe]
  omega

/-- If no polygon inside `L` has at most `k` qubits, every cycle of the restricted Tanner
graph is longer than `2 k`. -/
theorem lt_length_of_not_hasPolygon {k : ℕ} (h : ¬ HasPolygon rows L k) {x : Q ⊕ ι}
    (c : (tanner rows L).Walk x x) (hc : c.IsCycle) : 2 * k + 1 ≤ c.length := by
  by_contra hlt
  exact h ⟨x, c, hc, by omega⟩

end TannerBasics

/-- H3: two distinct rows share at most one qubit ("square-free", no Tanner 4-cycle;
`prep_cert.py:38-40`, `prepare.py:39`). -/
def SquareFree (rows : ι → Finset Q) : Prop :=
  ∀ i j, i ≠ j → ∀ q q', q ∈ rows i → q ∈ rows j → q' ∈ rows i → q' ∈ rows j → q = q'

theorem tanner_no_square {rows : ι → Finset Q} {L : Finset Q} (hsq : SquareFree rows)
    {a b c d : Q ⊕ ι} (hab : (tanner rows L).Adj a b) (hbc : (tanner rows L).Adj b c)
    (hcd : (tanner rows L).Adj c d) (hda : (tanner rows L).Adj d a) (hac : a ≠ c)
    (hbd : b ≠ d) : False := by
  rcases a with q0 | i0 <;> rcases b with q1 | i1 <;> rcases c with q2 | i2 <;>
    rcases d with q3 | i3
  all_goals try first
    | exact hab
    | exact hbc
    | exact hcd
  · obtain ⟨-, h1⟩ : q0 ∈ L ∧ q0 ∈ rows i1 := hab
    obtain ⟨-, h2⟩ : q2 ∈ L ∧ q2 ∈ rows i1 := hbc
    obtain ⟨-, h3⟩ : q2 ∈ L ∧ q2 ∈ rows i3 := hcd
    obtain ⟨-, h4⟩ : q0 ∈ L ∧ q0 ∈ rows i3 := hda
    exact hac (congrArg Sum.inl
      (hsq i1 i3 (fun h => hbd (congrArg Sum.inr h)) q0 q2 h1 h4 h2 h3))
  · obtain ⟨-, h1⟩ : q1 ∈ L ∧ q1 ∈ rows i0 := hab
    obtain ⟨-, h2⟩ : q1 ∈ L ∧ q1 ∈ rows i2 := hbc
    obtain ⟨-, h3⟩ : q3 ∈ L ∧ q3 ∈ rows i2 := hcd
    obtain ⟨-, h4⟩ : q3 ∈ L ∧ q3 ∈ rows i0 := hda
    exact hbd (congrArg Sum.inl
      (hsq i0 i2 (fun h => hac (congrArg Sum.inr h)) q1 q3 h1 h2 h4 h3))

/-- Under H3 every polygon has at least three qubits: a cycle of the Tanner graph has
length at least 6. -/
theorem six_le_length_of_isCycle {rows : ι → Finset Q} {L : Finset Q} (hsq : SquareFree rows)
    {x : Q ⊕ ι} {c : (tanner rows L).Walk x x} (hc : c.IsCycle) : 6 ≤ c.length := by
  have h3 := hc.three_le_length
  have h2 := two_mul_card_qubitsOf hc
  by_contra hlt
  have h4 : c.length = 4 := by omega
  have e0 : c.getVert 0 = x := c.getVert_zero
  have e4 : c.getVert 4 = x := by rw [← h4]; exact c.getVert_length
  have a01 : (tanner rows L).Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
  have a12 : (tanner rows L).Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
  have a23 : (tanner rows L).Adj (c.getVert 2) (c.getVert 3) := c.adj_getVert_succ (by omega)
  have a34 : (tanner rows L).Adj (c.getVert 3) (c.getVert 4) := c.adj_getVert_succ (by omega)
  have n13 : c.getVert 1 ≠ c.getVert 3 := by
    intro h
    have := hc.getVert_injOn (show (1 : ℕ) ∈ {i | 1 ≤ i ∧ i ≤ c.length} from ⟨le_refl _, by omega⟩)
      (show (3 : ℕ) ∈ {i | 1 ≤ i ∧ i ≤ c.length} from ⟨by omega, by omega⟩) h
    omega
  have n24 : c.getVert 2 ≠ c.getVert 4 := by
    intro h
    have := hc.getVert_injOn (show (2 : ℕ) ∈ {i | 1 ≤ i ∧ i ≤ c.length} from ⟨by omega, by omega⟩)
      (show (4 : ℕ) ∈ {i | 1 ≤ i ∧ i ≤ c.length} from ⟨by omega, by omega⟩) h
    omega
  rw [e0] at a01
  rw [e4] at a34 n24
  exact tanner_no_square hsq a01 a12 a23 a34 (Ne.symm n24) n13

/-! ### C6-R8 / C10-R7: the pairing graph is simple and regular -/

/-- A pairing of the zero-syndrome set `L`: for every row `i`, `π i` is an involution
without fixed points of `L ∩ rows i` (a perfect matching `M_i` of the qubits of `L` on the
row). -/
structure IsPairing (rows : ι → Finset Q) (L : Finset Q) (π : ι → Q → Q) : Prop where
  mem : ∀ i q, q ∈ L → q ∈ rows i → π i q ∈ L ∧ π i q ∈ rows i
  ne : ∀ i q, q ∈ L → q ∈ rows i → π i q ≠ q
  invol : ∀ i q, q ∈ L → q ∈ rows i → π i (π i q) = q

theorem exists_involution_of_even (s : Finset Q) (hs : Even s.card) :
    ∃ f : Q → Q, ∀ q ∈ s, f q ∈ s ∧ f q ≠ q ∧ f (f q) = q := by
  obtain ⟨n, hn⟩ := hs
  induction n generalizing s with
  | zero =>
    have h0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h0
    exact ⟨id, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
    have h1 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (s.erase a).card)
    have h2 : ((s.erase a).erase b).card = (s.erase a).card - 1 := Finset.card_erase_of_mem hb
    obtain ⟨f, hf⟩ := ih ((s.erase a).erase b) (by omega)
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hbs : b ∈ s := Finset.mem_of_mem_erase hb
    refine ⟨fun q => if q = a then b else if q = b then a else f q, ?_⟩
    intro q hq
    by_cases hqa : q = a
    · subst hqa
      simp [hba, hbs]
    · by_cases hqb : q = b
      · subst hqb
        simp [hqa, ha, Ne.symm hqa]
      · have hq' : q ∈ (s.erase a).erase b :=
          Finset.mem_erase.2 ⟨hqb, Finset.mem_erase.2 ⟨hqa, hq⟩⟩
        obtain ⟨h3, h4, h5⟩ := hf q hq'
        have h6 : f q ≠ b := Finset.ne_of_mem_erase h3
        have h7 : f q ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h3)
        have h8 : f q ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3)
        simp [hqa, hqb, h6, h7, h8, h4, h5]

/-- A zero-syndrome set can be paired up inside every row. -/
theorem exists_isPairing (rows : ι → Finset Q) (L : Finset Q)
    (hL : ∀ i, Even (L ∩ rows i).card) : ∃ π, IsPairing rows L π := by
  choose f hf using fun i => exists_involution_of_even (L ∩ rows i) (hL i)
  refine ⟨f, ⟨?_, ?_, ?_⟩⟩
  · intro i q hq hqi
    exact Finset.mem_inter.1 (hf i q (Finset.mem_inter.2 ⟨hq, hqi⟩)).1
  · intro i q hq hqi
    exact (hf i q (Finset.mem_inter.2 ⟨hq, hqi⟩)).2.1
  · intro i q hq hqi
    exact (hf i q (Finset.mem_inter.2 ⟨hq, hqi⟩)).2.2

/-- The pairing graph `G_π(L)`: vertices are the qubits of `L`, and `q` is joined to its
partner `π i q` on every row `i` through `q`.  It is a simple graph by construction (no
loops: `IsPairing.ne`; an edge is a set of two qubits, so there are no multiple edges). -/
def pairGraph (rows : ι → Finset Q) (L : Finset Q) (π : ι → Q → Q) (hπ : IsPairing rows L π) :
    SimpleGraph {q // q ∈ L} where
  Adj x y := ∃ i, x.1 ∈ rows i ∧ π i x.1 = y.1
  symm := ⟨by
    rintro x y ⟨i, hxi, hxy⟩
    refine ⟨i, ?_, ?_⟩
    · rw [← hxy]; exact (hπ.mem i x.1 x.2 hxi).2
    · rw [← hxy]; exact hπ.invol i x.1 x.2 hxi⟩
  loopless := ⟨by
    rintro x ⟨i, hxi, hxx⟩
    exact hπ.ne i x.1 x.2 hxi hxx⟩

/-- **C6-R8 / C10-R7 ("T4").**  Under H3 the partners of `q` on its different rows are
different, so the degree of `q` in the pairing graph is the number of rows through `q`
(3 for code6 and code10 by H2, 4 for code7): the pairing graph is simple and regular, and
every vertex has exactly one neighbour on each of its rows. -/
theorem pairGraph_degree [Fintype ι] {rows : ι → Finset Q} (hsq : SquareFree rows)
    {L : Finset Q} {π : ι → Q → Q} (hπ : IsPairing rows L π)
    [DecidableRel (pairGraph rows L π hπ).Adj] (x : {q // q ∈ L}) :
    (pairGraph rows L π hπ).degree x = (univ.filter fun i => x.1 ∈ rows i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun i hi =>
    (⟨π i x.1, (hπ.mem i x.1 x.2 (Finset.mem_filter.1 hi).2).1⟩ : {q // q ∈ L}))
  · intro i hi
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩
  · intro i hi j hj hij
    by_contra hne
    have hxi := (Finset.mem_filter.1 hi).2
    have hxj := (Finset.mem_filter.1 hj).2
    have h1 : π i x.1 = π j x.1 := congrArg Subtype.val hij
    have h2 := hsq i j hne x.1 (π i x.1) hxi hxj (hπ.mem i x.1 x.2 hxi).2
      (by rw [h1]; exact (hπ.mem j x.1 x.2 hxj).2)
    exact hπ.ne i x.1 x.2 hxi h2.symm
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨i, hxi, hxy⟩ := hy
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxi⟩, Subtype.ext hxy⟩

/-- **C6-R8 / C10-R7.**  If every qubit of `L` lies on exactly `c` rows, the pairing graph is
`c`-regular. -/
theorem pairGraph_isRegularOfDegree [Fintype ι] {rows : ι → Finset Q} (hsq : SquareFree rows)
    {L : Finset Q} {π : ι → Q → Q} (hπ : IsPairing rows L π)
    [DecidableRel (pairGraph rows L π hπ).Adj] {c : ℕ}
    (hdeg : ∀ q ∈ L, (univ.filter fun i => q ∈ rows i).card = c) :
    (pairGraph rows L π hπ).IsRegularOfDegree c := fun x => by
  rw [pairGraph_degree hsq hπ x]
  exact hdeg x.1 x.2

/-! ### C6-R10 / C10-R9: a cycle of the pairing graph gives a polygon of no greater size -/

/-- A walk of the pairing graph lifts to a walk of the Tanner graph of twice the length
whose edges are of the form "qubit `a'` — row `i`" where the walk uses the pairing edge of
`a'` on row `i`. -/
theorem exists_tanner_lift {rows : ι → Finset Q} {L : Finset Q} {π : ι → Q → Q}
    (hπ : IsPairing rows L π) {a b : {q // q ∈ L}} (w : (pairGraph rows L π hπ).Walk a b) :
    ∃ w' : (tanner rows L).Walk (Sum.inl a.1) (Sum.inl b.1), w'.length = 2 * w.length ∧
      ∀ e ∈ w'.edges, ∃ (a' b' : {q // q ∈ L}) (i : ι), s(a', b') ∈ w.edges ∧
        a'.1 ∈ rows i ∧ π i a'.1 = b'.1 ∧ e = s(Sum.inl a'.1, Sum.inr i) := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  | @cons a m b h w ih =>
    obtain ⟨w', hlen, hedges⟩ := ih
    have hh : ∃ i, a.1 ∈ rows i ∧ π i a.1 = m.1 := h
    obtain ⟨i, hai, ham⟩ := hh
    have hmi : m.1 ∈ rows i := by rw [← ham]; exact (hπ.mem i a.1 a.2 hai).2
    have h1 : (tanner rows L).Adj (Sum.inl a.1) (Sum.inr i) := ⟨a.2, hai⟩
    have h2 : (tanner rows L).Adj (Sum.inr i) (Sum.inl m.1) := ⟨m.2, hmi⟩
    refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w'), ?_, ?_⟩
    · simp only [SimpleGraph.Walk.length_cons, hlen]
      omega
    · intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · refine ⟨a, m, i, ?_, hai, ham, rfl⟩
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons.2 (Or.inl rfl)
      · refine ⟨m, a, i, ?_, hmi, ?_, Sym2.eq_swap⟩
        · rw [SimpleGraph.Walk.edges_cons]
          exact List.mem_cons.2 (Or.inl Sym2.eq_swap)
        · rw [← ham]; exact hπ.invol i a.1 a.2 hai
      · obtain ⟨a', b', j, h3, h4, h5, h6⟩ := hedges e he
        refine ⟨a', b', j, ?_, h4, h5, h6⟩
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons.2 (Or.inr h3)

/-- **C6-R10 / C10-R9 ("T5").**  A cycle of length `ℓ` in the pairing graph of `L` yields a
cycle of length at most `2 ℓ` in the Tanner graph restricted to `L`: a polygon inside `L`
with at most `ℓ` qubits.  (H3 is not needed for this step.) -/
theorem exists_tanner_cycle_of_pairGraph_cycle {rows : ι → Finset Q} {L : Finset Q}
    {π : ι → Q → Q} (hπ : IsPairing rows L π) {x : {q // q ∈ L}}
    {c : (pairGraph rows L π hπ).Walk x x} (hc : c.IsCycle) :
    ∃ (y : Q ⊕ ι) (c' : (tanner rows L).Walk y y), c'.IsCycle ∧ c'.length ≤ 2 * c.length := by
  classical
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ m _ h p =>
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, hnot⟩ := hc
    have hh : ∃ i, x.1 ∈ rows i ∧ π i x.1 = m.1 := h
    obtain ⟨i, hxi, hxm⟩ := hh
    have hmi : m.1 ∈ rows i := by rw [← hxm]; exact (hπ.mem i x.1 x.2 hxi).2
    obtain ⟨w', hlen, hedges⟩ := exists_tanner_lift hπ p
    have h1 : (tanner rows L).Adj (Sum.inl m.1) (Sum.inr i) := ⟨m.2, hmi⟩
    have h2 : (tanner rows L).Adj (Sum.inr i) (Sum.inl x.1) := ⟨x.2, hxi⟩
    have hxm' : m.1 ≠ x.1 := by rw [← hxm]; exact hπ.ne i x.1 x.2 hxi
    obtain ⟨A, hAdef⟩ : ∃ A : (tanner rows L).Walk (Sum.inl m.1) (Sum.inl x.1),
        A = SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) := ⟨_, rfl⟩
    have hA : A.IsPath := by
      rw [hAdef, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
      · simp
      · intro hmem
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hmem
        rcases List.mem_cons.1 hmem with h | h
        · cases h
        · exact hxm' (Sum.inl.inj (List.mem_singleton.1 h))
    have hAlen : A.length = 2 := by rw [hAdef]; rfl
    have hne : A ≠ w'.bypass := by
      intro heq
      have h3 : s(Sum.inl m.1, Sum.inr i) ∈ w'.bypass.edges := by
        rw [← heq, hAdef, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons.2 (Or.inl rfl)
      obtain ⟨a', b', j, h4, h5, h6, h7⟩ := hedges _ (w'.edges_bypass_subset_edges h3)
      rcases Sym2.eq_iff.1 h7 with ⟨h9, h10⟩ | ⟨h9, _⟩
      · have h11 : a'.1 = m.1 := (Sum.inl.inj h9).symm
        have h12 : j = i := (Sum.inr.inj h10).symm
        have h13 : b'.1 = x.1 := by
          rw [← h6, h11, h12, ← hxm]
          exact hπ.invol i x.1 x.2 hxi
        have h14 : a' = m := Subtype.ext h11
        have h15 : b' = x := Subtype.ext h13
        rw [h14, h15] at h4
        exact hnot (by rw [Sym2.eq_swap]; exact h4)
      · cases h9
    obtain ⟨y, c', hc', hl⟩ := Moore.exists_isCycle_of_two_paths hA w'.bypass_isPath hne
    refine ⟨y, c', hc', ?_⟩
    have h16 := w'.length_bypass_le_length
    simp only [SimpleGraph.Walk.length_cons] at hl ⊢
    omega

/-! ### C6-R9 / C10-R8: from the Moore bound to a short polygon -/

section ShortPolygon

variable [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}

/-- **C6-R8–R10 / C10-R7–R9, odd girth, general column degree.**  Let every qubit of the
nonempty zero-syndrome set `L` lie on at least `d + 1` rows (H2: `d + 1 = 3`; code7:
`d + 1 = 4`), and let distinct rows share at most one qubit (H3).  If
`|L| < 1 + (d + 1) (1 + d + ⋯ + d ^ (h - 1))`, there is a polygon inside `L` with at most
`2 h` qubits. -/
theorem hasPolygon_of_card_lt_odd {d h : ℕ}
    (hdeg : ∀ q ∈ L, d + 1 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card < 1 + (d + 1) * ∑ i ∈ range h, d ^ i) : HasPolygon rows L (2 * h) := by
  classical
  obtain ⟨π, hπ⟩ := exists_isPairing rows L hL
  have : Nonempty {q // q ∈ L} := let ⟨q, hq⟩ := hne; ⟨⟨q, hq⟩⟩
  have hdeg' : ∀ x, d + 1 ≤ (pairGraph rows L π hπ).degree x := by
    intro x
    rw [pairGraph_degree hsq hπ x]
    exact hdeg x.1 x.2
  have hcard' : Fintype.card {q // q ∈ L} < 1 + (d + 1) * ∑ i ∈ range h, d ^ i := by
    rw [Fintype.card_coe]
    exact hcard
  obtain ⟨x, c, hc, hl⟩ := Moore.exists_cycle_le_of_card_lt_odd hdeg' hcard'
  obtain ⟨y, c', hc', hl'⟩ := exists_tanner_cycle_of_pairGraph_cycle hπ hc
  exact ⟨y, c', hc', by omega⟩

/-- **C6-R8–R10 / C10-R7–R9, even girth, general column degree.**  Same hypotheses; if
`|L| < 2 (1 + d + ⋯ + d ^ (h - 1))`, there is a polygon inside `L` with at most `2 h - 1`
qubits. -/
theorem hasPolygon_of_card_lt_even {d h : ℕ}
    (hdeg : ∀ q ∈ L, d + 1 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card < 2 * ∑ i ∈ range h, d ^ i) : HasPolygon rows L (2 * h - 1) := by
  classical
  obtain ⟨π, hπ⟩ := exists_isPairing rows L hL
  have : Nonempty {q // q ∈ L} := let ⟨q, hq⟩ := hne; ⟨⟨q, hq⟩⟩
  have hdeg' : ∀ x, d + 1 ≤ (pairGraph rows L π hπ).degree x := by
    intro x
    rw [pairGraph_degree hsq hπ x]
    exact hdeg x.1 x.2
  have hcard' : Fintype.card {q // q ∈ L} < 2 * ∑ i ∈ range h, d ^ i := by
    rw [Fintype.card_coe]
    exact hcard
  obtain ⟨x, c, hc, hl⟩ := Moore.exists_cycle_lt_of_card_lt_even hdeg' hcard'
  obtain ⟨y, c', hc', hl'⟩ := exists_tanner_cycle_of_pairGraph_cycle hπ hc
  exact ⟨y, c', hc', by omega⟩

/-- Column degree at least 3, `|L| < 1 + 3 (2 ^ h - 1)`: a polygon with at most `2 h`
qubits. -/
theorem hasPolygon_cubic_odd {h : ℕ}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card < 1 + 3 * (2 ^ h - 1)) : HasPolygon rows L (2 * h) :=
  hasPolygon_of_card_lt_odd (d := 2) hdeg hsq hL hne (by rwa [Moore.sum_two_pow])

/-- Column degree at least 3, `|L| < 2 (2 ^ h - 1)`: a polygon with at most `2 h - 1`
qubits. -/
theorem hasPolygon_cubic_even {h : ℕ}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card < 2 * (2 ^ h - 1)) : HasPolygon rows L (2 * h - 1) :=
  hasPolygon_of_card_lt_even (d := 2) hdeg hsq hL hne (by rwa [Moore.sum_two_pow])

/-- Column degree at least 4 (code7), `|L| < 1 + 2 (3 ^ h - 1)`: a polygon with at most
`2 h` qubits. -/
theorem hasPolygon_quartic_odd {h : ℕ}
    (hdeg : ∀ q ∈ L, 4 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card < 1 + 2 * (3 ^ h - 1)) : HasPolygon rows L (2 * h) :=
  hasPolygon_of_card_lt_odd (d := 3) hdeg hsq hL hne (by
    have h2 := Moore.two_mul_sum_three_pow h
    omega)

/-- Column degree at least 4 (code7), `|L| < 3 ^ h - 1`: a polygon with at most `2 h - 1`
qubits. -/
theorem hasPolygon_quartic_even {h : ℕ}
    (hdeg : ∀ q ∈ L, 4 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty)
    (hcard : L.card < 3 ^ h - 1) : HasPolygon rows L (2 * h - 1) :=
  hasPolygon_of_card_lt_even (d := 3) hdeg hsq hL hne (by rwa [Moore.two_mul_sum_three_pow])

/-- The cubic Moore bound `M(g)` as the programs compute it (`cycles.cpp:118`,
`search.cpp:311`): `M(2h+1) = 1 + 3 (2^h - 1)`, `M(2h) = 2 (2^h - 1)`. -/
def mooreCubic (g : ℕ) : ℕ :=
  if g % 2 = 1 then 1 + 3 * (2 ^ (g / 2) - 1) else 2 * (2 ^ (g / 2) - 1)

/-- The values used by the programs: `M(3), …, M(10) = 4, 6, 10, 14, 22, 30, 46, 62`, and
`M(16) = 510` (the guard `search.cpp:315`). -/
theorem mooreCubic_values :
    mooreCubic 3 = 4 ∧ mooreCubic 4 = 6 ∧ mooreCubic 5 = 10 ∧ mooreCubic 6 = 14 ∧
    mooreCubic 7 = 22 ∧ mooreCubic 8 = 30 ∧ mooreCubic 9 = 46 ∧ mooreCubic 10 = 62 ∧
    mooreCubic 16 = 510 := by
  decide

/-- **C6-R9 / C10-R8 (the threshold `gmax`).**  The loop of the programs stops at the first
`g' = g + 1` with `M(g') > W` and sets `gmax = g`.  For a nonempty zero-syndrome set `L` with
`|L| ≤ W < M(g + 1)` (column degree ≥ 3, H3) there is a polygon inside `L` with at most `g`
qubits.  Monotonicity of `M` is not needed for this direction. -/
theorem hasPolygon_of_card_lt_mooreCubic
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) (g : ℕ)
    (hcard : L.card < mooreCubic (g + 1)) : HasPolygon rows L g := by
  unfold mooreCubic at hcard
  split_ifs at hcard with hg
  · obtain ⟨h, rfl⟩ : ∃ h, g = 2 * h := ⟨g / 2, by omega⟩
    have h1 : (2 * h + 1) / 2 = h := by omega
    rw [h1] at hcard
    exact hasPolygon_cubic_odd hdeg hsq hL hne hcard
  · obtain ⟨h, rfl⟩ : ∃ h, g = 2 * h + 1 := ⟨g / 2, by omega⟩
    have h1 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
    rw [h1] at hcard
    have h2 := hasPolygon_cubic_even hdeg hsq hL hne hcard
    have h3 : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
    rw [h3] at h2
    exact h2

/-- **C6-R9 / C10-R8, the per-cutoff table.**  For a nonempty zero-syndrome set `L` (column
degree ≥ 3, H3): `|L| ≤ 5, 9, 13, 21, 29, 45, 61` forces a polygon inside `L` with at most
`3, 4, 5, 6, 7, 8, 9` qubits. -/
theorem hasPolygon_table
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) :
    (L.card ≤ 5 → HasPolygon rows L 3) ∧ (L.card ≤ 9 → HasPolygon rows L 4) ∧
    (L.card ≤ 13 → HasPolygon rows L 5) ∧ (L.card ≤ 21 → HasPolygon rows L 6) ∧
    (L.card ≤ 29 → HasPolygon rows L 7) ∧ (L.card ≤ 45 → HasPolygon rows L 8) ∧
    (L.card ≤ 61 → HasPolygon rows L 9) := by
  have key : ∀ g, L.card < mooreCubic (g + 1) → HasPolygon rows L g :=
    hasPolygon_of_card_lt_mooreCubic hdeg hsq hL hne
  obtain ⟨-, m4, m5, m6, m7, m8, m9, m10, -⟩ := mooreCubic_values
  refine ⟨fun h => key 3 ?_, fun h => key 4 ?_, fun h => key 5 ?_, fun h => key 6 ?_,
    fun h => key 7 ?_, fun h => key 8 ?_, fun h => key 9 ?_⟩
  · rw [m4]; omega
  · rw [m5]; omega
  · rw [m6]; omega
  · rw [m7]; omega
  · rw [m8]; omega
  · rw [m9]; omega
  · rw [m10]; omega

/-- **code6 at cutoff 40** (decisive run): a nonempty zero-syndrome set of weight at most 40
contains a polygon with at most 8 qubits (`gmax = 8`, since `40 < 46 = M(9)`). -/
theorem code6_cutoff40
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) (hW : L.card ≤ 40) :
    HasPolygon rows L 8 :=
  (hasPolygon_table hdeg hsq hL hne).2.2.2.2.2.1 (by omega)

/-- **code10 at cutoff 30** (decisive runs): a nonempty zero-syndrome set of weight at most 30
contains a polygon with at most 8 qubits (`gmax = 8`, since `M(8) = 30 ≤ 30 < 46 = M(9)`). -/
theorem code10_cutoff30
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) (hW : L.card ≤ 30) :
    HasPolygon rows L 8 :=
  (hasPolygon_table hdeg hsq hL hne).2.2.2.2.2.1 (by omega)

/-- **`gmax < 3`: no roots are needed.**  Under H3 a nonempty zero-syndrome set with column
degree ≥ 3 has at least `4 = M(3)` qubits (in fact a polygon needs three qubits), so for
`W ≤ 3` the programs may return without enumerating roots (`cycles.cpp:121`). -/
theorem four_le_card_of_closed
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) : 4 ≤ L.card := by
  by_contra hlt
  obtain ⟨x, c, hc, hl⟩ := hasPolygon_of_card_lt_mooreCubic hdeg hsq hL hne 2
    (by rw [mooreCubic_values.1]; omega)
  have := six_le_length_of_isCycle hsq hc
  omega

end ShortPolygon

/-! ### C6-R11 / C10-R10: a shortest polygon is chordless -/

/-- In any simple graph: if `c` is a shortest cycle, of length at least 5, and two distinct
vertices `u`, `v` of `c` have a common neighbour `w`, then `u w` and `w v` are edges of `c`
(so `w` lies on `c` between `u` and `v`). -/
theorem edges_mem_of_shortest_cycle {V : Type*} {G : SimpleGraph V} {x : V} {c : G.Walk x x}
    (hc : c.IsCycle) (hmin : ∀ (y : V) (c' : G.Walk y y), c'.IsCycle → c.length ≤ c'.length)
    (h5 : 5 ≤ c.length) {u v w : V} (hu : u ∈ c.support) (hv : v ∈ c.support) (huv : u ≠ v)
    (huw : G.Adj u w) (hwv : G.Adj w v) : s(u, w) ∈ c.edges ∧ s(w, v) ∈ c.edges := by
  classical
  obtain ⟨c1, hc1def⟩ : ∃ c1 : G.Walk u u, c1 = c.rotate u hu := ⟨_, rfl⟩
  have hc1 : c1.IsCycle := by rw [hc1def]; exact hc.rotate hu
  have hv1 : v ∈ c1.support := by rw [hc1def]; exact (c.mem_support_rotate_iff u hu).2 hv
  have hlen1 : c1.length = c.length := by rw [hc1def]; exact c.length_rotate u hu
  have hedges1 : ∀ e, e ∈ c1.edges → e ∈ c.edges := by
    intro e he
    rw [hc1def] at he
    exact (c.rotate_edges u hu).mem_iff.1 he
  obtain ⟨p1, hp1def⟩ : ∃ p1 : G.Walk u v, p1 = c1.takeUntil v hv1 := ⟨_, rfl⟩
  obtain ⟨p2, hp2def⟩ : ∃ p2 : G.Walk v u, p2 = c1.dropUntil v hv1 := ⟨_, rfl⟩
  have hspec : p1.append p2 = c1 := by rw [hp1def, hp2def]; exact c1.take_spec hv1
  have hp1 : p1.IsPath := by rw [hp1def]; exact hc1.isPath_takeUntil hv1
  have hp2 : p2.IsPath := by
    apply SimpleGraph.Walk.IsCycle.isPath_of_append_right (p := p1)
      (SimpleGraph.Walk.not_nil_of_ne huv)
    rw [hspec]
    exact hc1
  have hlen : p1.length + p2.length = c.length := by
    rw [← hlen1, ← hspec, SimpleGraph.Walk.length_append]
  have hp1e : ∀ e, e ∈ p1.edges → e ∈ c.edges := by
    intro e he
    rw [hp1def] at he
    exact hedges1 e (c1.edges_takeUntil_subset_edges hv1 he)
  have hp2e : ∀ e, e ∈ p2.edges → e ∈ c.edges := by
    intro e he
    rw [hp2def] at he
    exact hedges1 e (c1.edges_dropUntil_subset_edges hv1 he)
  obtain ⟨A, hAdef⟩ : ∃ A : G.Walk u v,
      A = SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv SimpleGraph.Walk.nil) := ⟨_, rfl⟩
  have hA : A.IsPath := by
    rw [hAdef, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.support_nil]
      intro hmem
      exact hwv.ne (List.mem_singleton.1 hmem)
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact huw.ne h
      · exact huv (List.mem_singleton.1 h)
  have hAlen : A.length = 2 := by rw [hAdef]; rfl
  have hAe1 : s(u, w) ∈ A.edges := by
    rw [hAdef, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons.2 (Or.inl rfl)
  have hAe2 : s(w, v) ∈ A.edges := by
    rw [hAdef, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
  by_cases h1 : A = p1
  · exact ⟨hp1e _ (h1 ▸ hAe1), hp1e _ (h1 ▸ hAe2)⟩
  by_cases h2 : A = p2.reverse
  · have hsub : ∀ e, e ∈ A.edges → e ∈ c.edges := by
      intro e he
      rw [h2, SimpleGraph.Walk.edges_reverse] at he
      exact hp2e e (List.mem_reverse.1 he)
    exact ⟨hsub _ hAe1, hsub _ hAe2⟩
  exfalso
  rcases Nat.le_total p1.length p2.length with hle | hle
  · obtain ⟨y, c', hc', hl⟩ := Moore.exists_isCycle_of_two_paths hA hp1 h1
    have h3 := hmin y c' hc'
    omega
  · obtain ⟨y, c', hc', hl⟩ :=
      Moore.exists_isCycle_of_two_paths hA ((p2.isPath_reverse_iff).2 hp2) h2
    have h3 := hmin y c' hc'
    have h4 := p2.length_reverse
    omega

/-- A polygon (cycle of a restricted Tanner graph) is *chordless*: whenever a row `e`
contains two different qubits `q`, `q'` of the polygon, `e` is a row of the polygon and
`q`, `q'` are its two neighbours on the polygon.  Since a vertex of a cycle has exactly two
neighbours on it, this is the definition of the rule catalogue: every row contains at most
two qubits of the polygon (`Chordless.card_inter_le_two`), and the rows containing two are
the rows `c_i` of the polygon, each with exactly `q_i`, `q_{i+1}`. -/
def Chordless (rows : ι → Finset Q) {L : Finset Q} {x : Q ⊕ ι}
    (c : (tanner rows L).Walk x x) : Prop :=
  ∀ (e : ι) (q q' : Q), q ≠ q' → Sum.inl q ∈ c.support → Sum.inl q' ∈ c.support →
    q ∈ rows e → q' ∈ rows e →
      s(Sum.inl q, Sum.inr e) ∈ c.edges ∧ s(Sum.inr e, Sum.inl q') ∈ c.edges

/-- **C6-R11 / C10-R10 ("T6").**  Under H3 a polygon inside `L` of least size is chordless
(`cycles.cpp:89`, chord tests `cycles.cpp:96-102`, `search.cpp:272-278`). -/
theorem chordless_of_shortest {rows : ι → Finset Q} {L : Finset Q} (hsq : SquareFree rows)
    {x : Q ⊕ ι} {c : (tanner rows L).Walk x x} (hc : c.IsCycle)
    (hmin : ∀ (y : Q ⊕ ι) (c' : (tanner rows L).Walk y y), c'.IsCycle → c.length ≤ c'.length) :
    Chordless rows c := by
  intro e q q' hne hq hq' hqe hq'e
  have h6 := six_le_length_of_isCycle hsq hc
  have hqL := mem_of_inl_mem_support_cycle hc hq
  have hq'L := mem_of_inl_mem_support_cycle hc hq'
  exact edges_mem_of_shortest_cycle hc hmin (by omega) hq hq'
    (fun h => hne (Sum.inl.inj h))
    (show (tanner rows L).Adj (Sum.inl q) (Sum.inr e) from ⟨hqL, hqe⟩)
    (show (tanner rows L).Adj (Sum.inr e) (Sum.inl q') from ⟨hq'L, hq'e⟩)

/-- A chordless polygon has at most two qubits on every row. -/
theorem Chordless.card_inter_le_two {rows : ι → Finset Q} {L : Finset Q} {x : Q ⊕ ι}
    {c : (tanner rows L).Walk x x} (hc : c.IsCycle) (hch : Chordless rows c) (e : ι) :
    (qubitsOf c ∩ rows e).card ≤ 2 := by
  classical
  by_contra hlt
  obtain ⟨q1, h1, q2, h2, q3, h3, h12, h13, h23⟩ :=
    Finset.two_lt_card.1 (by omega : 2 < (qubitsOf c ∩ rows e).card)
  have m1 := mem_qubitsOf.1 (Finset.mem_inter.1 h1).1
  have m2 := mem_qubitsOf.1 (Finset.mem_inter.1 h2).1
  have m3 := mem_qubitsOf.1 (Finset.mem_inter.1 h3).1
  have r1 := (Finset.mem_inter.1 h1).2
  have r2 := (Finset.mem_inter.1 h2).2
  have r3 := (Finset.mem_inter.1 h3).2
  have e1 := (hch e q1 q2 h12 m1 m2 r1 r2).2
  have e2 := (hch e q2 q1 (Ne.symm h12) m2 m1 r2 r1).2
  have e3 := (hch e q1 q3 h13 m1 m3 r1 r3).2
  have he : Sum.inr e ∈ c.support := c.fst_mem_support_of_mem_edges e1
  have hcard := hc.ncard_neighborSet_toSubgraph_eq_two he
  have hsub : (({Sum.inl q1, Sum.inl q2, Sum.inl q3} : Finset (Q ⊕ ι)) : Set (Q ⊕ ι)) ⊆
      c.toSubgraph.neighborSet (Sum.inr e) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    rcases hz with rfl | rfl | rfl
    · exact e2
    · exact e1
    · exact e3
  have hfin : (c.toSubgraph.neighborSet (Sum.inr e)).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  have h4 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at h4
  have h5 : ({Sum.inl q1, Sum.inl q2, Sum.inl q3} : Finset (Q ⊕ ι)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h23
    · simp [h12, h13]
  omega

/-! ### C6-R15 / C10-R14: no extension may create a shorter polygon -/

/-- The qubit graph induced on the selected set `s` (`adj` masks of the programs): two
different qubits of `s` are adjacent when they lie on a common row. -/
def qubitGraph (rows : ι → Finset Q) (s : Finset Q) : SimpleGraph Q where
  Adj x y := x ≠ y ∧ x ∈ s ∧ y ∈ s ∧ ∃ i, x ∈ rows i ∧ y ∈ rows i
  symm := ⟨by
    rintro x y ⟨h1, h2, h3, i, h4, h5⟩
    exact ⟨h1.symm, h3, h2, i, h5, h4⟩⟩
  loopless := ⟨by
    rintro x ⟨h, -⟩
    exact h rfl⟩

theorem mem_of_qubitGraph_walk {rows : ι → Finset Q} {s : Finset Q} {x y : Q}
    (w : (qubitGraph rows s).Walk x y) (hx : x ∈ s) : y ∈ s := by
  induction w with
  | nil => exact hx
  | @cons a b c h w ih => exact ih h.2.2.1

/-- A walk of the qubit graph on `s` lifts to a walk of the Tanner graph restricted to `s` of
twice the length. -/
theorem exists_tanner_walk_of_qubitGraph_walk {rows : ι → Finset Q} {s : Finset Q} {x y : Q}
    (w : (qubitGraph rows s).Walk x y) :
    ∃ w' : (tanner rows s).Walk (Sum.inl x) (Sum.inl y), w'.length = 2 * w.length := by
  induction w with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons a b c h w ih =>
    obtain ⟨w', hw'⟩ := ih
    have hh : a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ ∃ i, a ∈ rows i ∧ b ∈ rows i := h
    obtain ⟨-, ha, hb, i, hai, hbi⟩ := hh
    have h1 : (tanner rows s).Adj (Sum.inl a) (Sum.inr i) := ⟨ha, hai⟩
    have h2 : (tanner rows s).Adj (Sum.inr i) (Sum.inl b) := ⟨hb, hbi⟩
    refine ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 w'), ?_⟩
    simp only [SimpleGraph.Walk.length_cons, hw']
    omega

/-- **C6-R15 / C10-R14 ("T9", the lemma behind `makesShortCycle`).**  Let `q ∉ s` lie on two
different rows `a ≠ b`, let `x ∈ s ∩ a` and `y ∈ s ∩ b`, and suppose `x` and `y` are joined
by a walk of `e` edges in the qubit graph on `s`.  Then `s ∪ {q}` contains a polygon with at
most `e + 2` qubits.  (H3 is not needed; with H3 one has moreover `e ≥ 1`.  The program finds
such a walk with `e ≤ seedG - 3` by the bidirectional search over the `adj` masks,
`cycles.cpp:253-262`, `search.cpp:191-198`.) -/
theorem hasPolygon_of_new_qubit {rows : ι → Finset Q} {s : Finset Q} {q : Q} (hq : q ∉ s)
    {a b : ι} (hab : a ≠ b) (hqa : q ∈ rows a) (hqb : q ∈ rows b) {x y : Q} (hx : x ∈ s)
    (hxa : x ∈ rows a) (hyb : y ∈ rows b) (w : (qubitGraph rows s).Walk x y) :
    HasPolygon rows (insert q s) (w.length + 2) := by
  classical
  have hy : y ∈ s := mem_of_qubitGraph_walk w hx
  obtain ⟨w0, hw0⟩ := exists_tanner_walk_of_qubitGraph_walk w
  have hle : tanner rows s ≤ tanner rows (insert q s) :=
    tanner_mono rows (Finset.subset_insert q s)
  have hqs : q ∈ insert q s := Finset.mem_insert_self q s
  have h1 : (tanner rows (insert q s)).Adj (Sum.inr a) (Sum.inl x) :=
    ⟨Finset.mem_insert_of_mem hx, hxa⟩
  have h2 : (tanner rows (insert q s)).Adj (Sum.inl y) (Sum.inr b) :=
    ⟨Finset.mem_insert_of_mem hy, hyb⟩
  have h3 : (tanner rows (insert q s)).Adj (Sum.inr a) (Sum.inl q) := ⟨hqs, hqa⟩
  have h4 : (tanner rows (insert q s)).Adj (Sum.inl q) (Sum.inr b) := ⟨hqs, hqb⟩
  -- the walk `a x … y b` avoiding `q`
  obtain ⟨W, hWdef⟩ : ∃ W : (tanner rows (insert q s)).Walk (Sum.inr a) (Sum.inr b),
      W = SimpleGraph.Walk.cons h1 ((w0.mapLe hle).concat h2) := ⟨_, rfl⟩
  have hWlen : W.length = 2 * w.length + 2 := by
    rw [hWdef, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_mapLe, hw0]
  have hWq : Sum.inl q ∉ W.support := by
    intro hmem
    rw [hWdef, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
      SimpleGraph.Walk.support_mapLe_eq_support] at hmem
    rcases List.mem_cons.1 hmem with h | h
    · cases h
    · rcases List.mem_append.1 h with h | h
      · rcases eq_or_exists_adj_of_mem_support w0 h with h' | ⟨z, hz⟩
        · exact hq (Sum.inl.inj h' ▸ hx)
        · exact hq (mem_of_tanner_adj_inl hz)
      · cases List.mem_singleton.1 h
  -- the path `a q b`
  obtain ⟨A, hAdef⟩ : ∃ A : (tanner rows (insert q s)).Walk (Sum.inr a) (Sum.inr b),
      A = SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 SimpleGraph.Walk.nil) := ⟨_, rfl⟩
  have hA : A.IsPath := by
    rw [hAdef, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.support_nil]
      intro hmem
      cases List.mem_singleton.1 hmem
    · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · cases h
      · exact hab (Sum.inr.inj (List.mem_singleton.1 h))
  have hAlen : A.length = 2 := by rw [hAdef]; rfl
  have hAq : Sum.inl q ∈ A.support := by
    rw [hAdef, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
    exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))
  have hne : A ≠ W.bypass := by
    intro heq
    exact hWq (W.support_bypass_subset_support (heq ▸ hAq))
  obtain ⟨z, c, hc, hl⟩ := Moore.exists_isCycle_of_two_paths hA W.bypass_isPath hne
  have h5 := W.length_bypass_le_length
  exact ⟨z, c, hc, by omega⟩

/-- **C6-R15 / C10-R14 (the rule).**  Let the target `L ⊇ s` contain no polygon with fewer
than `g` qubits (`k(L) = seedG = g`).  If a qubit `q ∉ s` lies on two rows `a ≠ b` that touch
`s` in qubits joined by a walk of at most `g - 3` edges of the qubit graph on `s`
(`makesShortCycle(q)` is true), then `q ∉ L`. -/
theorem not_mem_of_makesShortCycle {rows : ι → Finset Q} {L s : Finset Q} {g : ℕ}
    (hgirth : ¬ HasPolygon rows L (g - 1)) (hs : s ⊆ L) {q : Q} (hq : q ∉ s) {a b : ι}
    (hab : a ≠ b) (hqa : q ∈ rows a) (hqb : q ∈ rows b) {x y : Q} (hx : x ∈ s)
    (hxa : x ∈ rows a) (hyb : y ∈ rows b) (w : (qubitGraph rows s).Walk x y)
    (hw : w.length + 3 ≤ g) : q ∉ L := by
  intro hqL
  apply hgirth
  refine (hasPolygon_of_new_qubit hq hab hqa hqb hx hxa hyb w).mono ?_ (by omega)
  intro z hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact hqL
  · exact hs hz

/-! ### C10-R17: no third hit on a row (counts 4 + 8 + 16, + 11, + 32) -/

section ThirdHit

/-- Growth of the level sets of `QEDVerify.Moore` when the degree bound is only known on the
level itself (the shared `Moore.level_succ_card` asks for it at every vertex; in the Tanner
graph qubits and rows have different degrees). -/
theorem level_succ_card_local {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d g : ℕ} (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length) (v : V)
    (B : Finset V) (i : ℕ) (hdeg : ∀ w ∈ Moore.level G v B i, d + 1 ≤ G.degree w)
    (hi : 2 * i + 4 < g) :
    d * (Moore.level G v B i).card ≤ (Moore.level G v B (i + 1)).card := by
  classical
  let N : V → Finset V := fun w => (G.neighborFinset w).filter fun x =>
    ∃ p : G.Walk v w, p.IsPath ∧ p.length = i + 1 ∧ p.getVert 1 ∈ B ∧ x ∉ p.support
  have hNsub : ∀ w ∈ Moore.level G v B i, N w ⊆ Moore.level G v B (i + 1) := by
    intro w _ x hx
    obtain ⟨hxw, p, hp, hpl, hpB, hxp⟩ := Finset.mem_filter.1 hx
    have hadj : G.Adj w x := (G.mem_neighborFinset w x).1 hxw
    rw [Moore.mem_level]
    refine ⟨p.concat hadj, hp.concat hxp hadj, by simp [hpl], ?_⟩
    have h1 : 1 ≤ p.length := by omega
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
    simpa [h1] using hpB
  have hNcard : ∀ w ∈ Moore.level G v B i, d ≤ (N w).card := by
    intro w hw
    obtain ⟨p, hp, hpl, hpB⟩ := Moore.mem_level.1 hw
    have hsub : (G.neighborFinset w).erase (p.getVert (p.length - 1)) ⊆ N w := by
      intro x hx
      obtain ⟨hne, hxw⟩ := Finset.mem_erase.1 hx
      refine Finset.mem_filter.2 ⟨hxw, p, hp, hpl, hpB, fun hxp => hne ?_⟩
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).1 hxw
      exact Moore.eq_getVert_of_adj_end hg hp (by omega) hxp hadj.symm
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w)
      (a := p.getVert (p.length - 1))
    have h3 := hdeg w hw
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
    omega
  have hdisj : ((Moore.level G v B i : Finset V) : Set V).PairwiseDisjoint N := by
    intro w _ w' _ hww
    change Disjoint (N w) (N w')
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hxw, p, hp, hpl, hpB, hxp⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxw', p', hp', hpl', hpB', hxp'⟩ := Finset.mem_filter.1 hx'
    have hadj : G.Adj w x := (G.mem_neighborFinset w x).1 hxw
    have hadj' : G.Adj w' x := (G.mem_neighborFinset w' x).1 hxw'
    have hne : p.concat hadj ≠ p'.concat hadj' := by
      intro hcc
      have h1 := congrArg SimpleGraph.Walk.penultimate hcc
      simp only [SimpleGraph.Walk.penultimate_concat] at h1
      exact hww h1
    obtain ⟨y, c, hc, hcl⟩ :=
      Moore.exists_isCycle_of_two_paths (hp.concat hxp hadj) (hp'.concat hxp' hadj') hne
    have h1 := hg y c hc
    simp only [SimpleGraph.Walk.length_concat] at hcl
    omega
  calc d * (Moore.level G v B i).card = ∑ _w ∈ Moore.level G v B i, d := by simp [mul_comm]
    _ ≤ ∑ w ∈ Moore.level G v B i, (N w).card := Finset.sum_le_sum hNcard
    _ = ((Moore.level G v B i).biUnion N).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Moore.level G v B (i + 1)).card :=
        Finset.card_le_card (Finset.biUnion_subset.2 hNsub)

/-- A vertex of level `i` of degree at least 2 has a neighbour in level `i + 1`, as soon as
there is no cycle of length `≤ i + 2`. -/
theorem exists_adj_level_succ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : ℕ} (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length) (v : V)
    (B : Finset V) (i : ℕ) (hi : i + 2 < g) {w : V} (hw : w ∈ Moore.level G v B i)
    (hdeg : 2 ≤ G.degree w) : ∃ z ∈ Moore.level G v B (i + 1), G.Adj w z := by
  classical
  obtain ⟨p, hp, hpl, hpB⟩ := Moore.mem_level.1 hw
  have h1 : 0 < ((G.neighborFinset w).erase (p.getVert (p.length - 1))).card := by
    have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w)
      (a := p.getVert (p.length - 1))
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.1 h1
  obtain ⟨hne, hzw⟩ := Finset.mem_erase.1 hz
  have hadj : G.Adj w z := (G.mem_neighborFinset w z).1 hzw
  have hzp : z ∉ p.support := fun hzp =>
    hne (Moore.eq_getVert_of_adj_end hg hp (by omega) hzp hadj.symm)
  refine ⟨z, ?_, hadj⟩
  rw [Moore.mem_level]
  refine ⟨p.concat hadj, hp.concat hzp hadj, by simp [hpl], ?_⟩
  have h3 : 1 ≤ p.length := by omega
  rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
  simpa [h3] using hpB

variable [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}

theorem tanner_degree_inl [DecidableRel (tanner rows L).Adj] {q : Q} (hq : q ∈ L) :
    (tanner rows L).degree (Sum.inl q) = (univ.filter fun i => q ∈ rows i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (tanner rows L).neighborFinset (Sum.inl q)
      = (univ.filter fun i => q ∈ rows i).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    rcases z with q' | i
    · simp
    · simp [hq]
  rw [h, Finset.card_map]

theorem tanner_degree_inr [DecidableRel (tanner rows L).Adj] (i : ι) :
    (tanner rows L).degree (Sum.inr i) = (L ∩ rows i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (tanner rows L).neighborFinset (Sum.inr i)
      = (L ∩ rows i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    rcases z with q | i'
    · simp
    · simp
  rw [h, Finset.card_map]

/-- The tree of the proof of C10-R17, as level sets `ℓ 0, ℓ 1, …` in the Tanner graph
restricted to `L`, rooted at a row `c₀` with at least four qubits of `L`: `ℓ i` is the set
of ends of paths of length `i + 1` from `c₀` (qubits for even `i`, rows for odd `i`).  If
every cycle has length at least `g`: qubit levels double, row levels do not shrink, levels
are pairwise disjoint, as far as `g` allows. -/
theorem third_hit_core (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) {c₀ : ι} (h4 : 4 ≤ (L ∩ rows c₀).card) {g : ℕ}
    (hg : ∀ (x : Q ⊕ ι) (c : (tanner rows L).Walk x x), c.IsCycle → g ≤ c.length) :
    ∃ ℓ : ℕ → Finset (Q ⊕ ι),
      4 ≤ (ℓ 0).card ∧
      (∀ i, i % 2 = 0 → 2 * i + 4 < g → 2 * (ℓ i).card ≤ (ℓ (i + 1)).card) ∧
      (∀ i, i % 2 = 1 → 2 * i + 4 < g → (ℓ i).card ≤ (ℓ (i + 1)).card) ∧
      (∀ i j, i ≠ j → i + j + 2 < g → Disjoint (ℓ i) (ℓ j)) ∧
      (∀ i, i % 2 = 0 → ∀ z ∈ ℓ i, ∃ q ∈ L, z = Sum.inl q) ∧
      (∀ i, i % 2 = 1 → i + 2 < g → ∀ w ∈ ℓ i, ∃ z ∈ ℓ (i + 1), (tanner rows L).Adj w z) := by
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
  refine ⟨Moore.level (tanner rows L) (Sum.inr c₀) B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Finset.card_le_card (Moore.subset_level_zero hB)
    omega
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
  · intro i hi hlt w hw
    obtain ⟨j, rfl, hj⟩ := (hside i w hw).2 hi
    exact exists_adj_level_succ hg (Sum.inr c₀) B i hlt hw (by rw [tanner_degree_inr]; exact hj)

/-- **C10-R17, first count (4 + 8 + 16).**  Let every qubit of the zero-syndrome set `L` lie
on at least 3 rows.  If some row contains at least 4 qubits of `L` and no polygon inside `L`
has at most 5 qubits (`k(L) ≥ 6`), then `|L| ≥ 28`.  (H3 is not needed: it is implied inside
`L` by the absence of short polygons.) -/
theorem card_ge_28_of_four_hits (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) {c₀ : ι} (h4 : 4 ≤ (L ∩ rows c₀).card)
    (hgirth : ¬ HasPolygon rows L 5) : 28 ≤ L.card := by
  classical
  obtain ⟨ℓ, h0, hev, hodd, hdisj, hq, -⟩ := third_hit_core hdeg hL h4 (g := 11)
    (fun x c hc => lt_length_of_not_hasPolygon hgirth c hc)
  have h1 : 2 * (ℓ 0).card ≤ (ℓ 1).card := hev 0 (by omega) (by omega)
  have h2 : (ℓ 1).card ≤ (ℓ 2).card := hodd 1 (by omega) (by omega)
  have h3 : 2 * (ℓ 2).card ≤ (ℓ 3).card := hev 2 (by omega) (by omega)
  have h5 : (ℓ 3).card ≤ (ℓ 4).card := hodd 3 (by omega) (by omega)
  have hsubL : ∀ i, i % 2 = 0 → ℓ i ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro i hi z hz
    obtain ⟨q, hqL, rfl⟩ := hq i hi z hz
    exact Finset.mem_map.2 ⟨q, hqL, rfl⟩
  have d02 := hdisj 0 2 (by omega) (by omega)
  have d04 := hdisj 0 4 (by omega) (by omega)
  have d24 := hdisj 2 4 (by omega) (by omega)
  have hcard : (ℓ 0 ∪ ℓ 2 ∪ ℓ 4).card = (ℓ 0).card + (ℓ 2).card + (ℓ 4).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d04, d24⟩),
      Finset.card_union_of_disjoint d02]
  have hsub : ℓ 0 ∪ ℓ 2 ∪ ℓ 4 ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ :=
    Finset.union_subset (Finset.union_subset (hsubL 0 (by omega)) (hsubL 2 (by omega)))
      (hsubL 4 (by omega))
  have h6 := Finset.card_le_card hsub
  rw [Finset.card_map, hcard] at h6
  omega

/-- **C10-R17, second count (4 + 8 + 16 + 11).**  Let every qubit of the zero-syndrome set
`L` lie on exactly 3 rows.  If some row contains at least 4 qubits of `L` and no polygon
inside `L` has at most 6 qubits (`k(L) ≥ 7`), then `|L| ≥ 39`: the 32 rows at depth 6 are
distinct and each needs a new qubit, and a qubit lies on only 3 rows. -/
theorem card_ge_39_of_four_hits (hdeg : ∀ q ∈ L, (univ.filter fun i => q ∈ rows i).card = 3)
    (hL : ∀ i, Even (L ∩ rows i).card) {c₀ : ι} (h4 : 4 ≤ (L ∩ rows c₀).card)
    (hgirth : ¬ HasPolygon rows L 6) : 39 ≤ L.card := by
  classical
  obtain ⟨ℓ, h0, hev, hodd, hdisj, hq, hnbr⟩ :=
    third_hit_core (fun q hq => (hdeg q hq).ge) hL h4 (g := 13)
      (fun x c hc => lt_length_of_not_hasPolygon hgirth c hc)
  have h1 : 2 * (ℓ 0).card ≤ (ℓ 1).card := hev 0 (by omega) (by omega)
  have h2 : (ℓ 1).card ≤ (ℓ 2).card := hodd 1 (by omega) (by omega)
  have h3 : 2 * (ℓ 2).card ≤ (ℓ 3).card := hev 2 (by omega) (by omega)
  have h5 : (ℓ 3).card ≤ (ℓ 4).card := hodd 3 (by omega) (by omega)
  have h7 : 2 * (ℓ 4).card ≤ (ℓ 5).card := hev 4 (by omega) (by omega)
  have hnb : ∀ w ∈ ℓ 5, ∃ z ∈ ℓ 6, (tanner rows L).Adj w z := hnbr 5 (by omega) (by omega)
  have h8 : (ℓ 5).card ≤ 3 * (ℓ 6).card := by
    have hsub5 : ℓ 5 ⊆ (ℓ 6).biUnion fun z => (tanner rows L).neighborFinset z := by
      intro w hw
      obtain ⟨z, hz, hadj⟩ := hnb w hw
      refine Finset.mem_biUnion.2 ⟨z, hz, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj.symm
    calc (ℓ 5).card
        ≤ ((ℓ 6).biUnion fun z => (tanner rows L).neighborFinset z).card :=
          Finset.card_le_card hsub5
      _ ≤ ∑ z ∈ ℓ 6, ((tanner rows L).neighborFinset z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ ℓ 6, 3 := Finset.sum_le_sum fun z hz => by
          obtain ⟨q, hqL, rfl⟩ := hq 6 (by omega) z hz
          rw [SimpleGraph.card_neighborFinset_eq_degree, tanner_degree_inl hqL]
          exact (hdeg q hqL).le
      _ = 3 * (ℓ 6).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsubL : ∀ i, i % 2 = 0 → ℓ i ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro i hi z hz
    obtain ⟨q, hqL, rfl⟩ := hq i hi z hz
    exact Finset.mem_map.2 ⟨q, hqL, rfl⟩
  have d02 := hdisj 0 2 (by omega) (by omega)
  have d04 := hdisj 0 4 (by omega) (by omega)
  have d24 := hdisj 2 4 (by omega) (by omega)
  have d06 := hdisj 0 6 (by omega) (by omega)
  have d26 := hdisj 2 6 (by omega) (by omega)
  have d46 := hdisj 4 6 (by omega) (by omega)
  have hcard : (ℓ 0 ∪ ℓ 2 ∪ ℓ 4 ∪ ℓ 6).card
      = (ℓ 0).card + (ℓ 2).card + (ℓ 4).card + (ℓ 6).card := by
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d06, d26⟩, d46⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d04, d24⟩),
      Finset.card_union_of_disjoint d02]
  have hsub : ℓ 0 ∪ ℓ 2 ∪ ℓ 4 ∪ ℓ 6 ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (hsubL 0 (by omega))
      (hsubL 2 (by omega))) (hsubL 4 (by omega))) (hsubL 6 (by omega))
  have h6 := Finset.card_le_card hsub
  rw [Finset.card_map, hcard] at h6
  omega

/-- **C10-R17, third count (4 + 8 + 16 + 32).**  Let every qubit of the zero-syndrome set `L`
lie on at least 3 rows.  If some row contains at least 4 qubits of `L` and no polygon inside
`L` has at most 7 qubits (`k(L) ≥ 8`), then `|L| ≥ 60`. -/
theorem card_ge_60_of_four_hits (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) {c₀ : ι} (h4 : 4 ≤ (L ∩ rows c₀).card)
    (hgirth : ¬ HasPolygon rows L 7) : 60 ≤ L.card := by
  classical
  obtain ⟨ℓ, h0, hev, hodd, hdisj, hq, -⟩ := third_hit_core hdeg hL h4 (g := 15)
    (fun x c hc => lt_length_of_not_hasPolygon hgirth c hc)
  have h1 : 2 * (ℓ 0).card ≤ (ℓ 1).card := hev 0 (by omega) (by omega)
  have h2 : (ℓ 1).card ≤ (ℓ 2).card := hodd 1 (by omega) (by omega)
  have h3 : 2 * (ℓ 2).card ≤ (ℓ 3).card := hev 2 (by omega) (by omega)
  have h5 : (ℓ 3).card ≤ (ℓ 4).card := hodd 3 (by omega) (by omega)
  have h7 : 2 * (ℓ 4).card ≤ (ℓ 5).card := hev 4 (by omega) (by omega)
  have h8 : (ℓ 5).card ≤ (ℓ 6).card := hodd 5 (by omega) (by omega)
  have hsubL : ∀ i, i % 2 = 0 → ℓ i ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro i hi z hz
    obtain ⟨q, hqL, rfl⟩ := hq i hi z hz
    exact Finset.mem_map.2 ⟨q, hqL, rfl⟩
  have d02 := hdisj 0 2 (by omega) (by omega)
  have d04 := hdisj 0 4 (by omega) (by omega)
  have d24 := hdisj 2 4 (by omega) (by omega)
  have d06 := hdisj 0 6 (by omega) (by omega)
  have d26 := hdisj 2 6 (by omega) (by omega)
  have d46 := hdisj 4 6 (by omega) (by omega)
  have hcard : (ℓ 0 ∪ ℓ 2 ∪ ℓ 4 ∪ ℓ 6).card
      = (ℓ 0).card + (ℓ 2).card + (ℓ 4).card + (ℓ 6).card := by
    rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d06, d26⟩, d46⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d04, d24⟩),
      Finset.card_union_of_disjoint d02]
  have hsub : ℓ 0 ∪ ℓ 2 ∪ ℓ 4 ∪ ℓ 6 ⊆ L.map ⟨Sum.inl, Sum.inl_injective⟩ :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (hsubL 0 (by omega))
      (hsubL 2 (by omega))) (hsubL 4 (by omega))) (hsubL 6 (by omega))
  have h6 := Finset.card_le_card hsub
  rw [Finset.card_map, hcard] at h6
  omega

/-- **C10-R17 (`rowsArePairs`, `search.cpp:178-182`).**  Let every qubit of the zero-syndrome
set `L` lie on exactly 3 rows.  If `k(L) ≥ 6` and `|L| < 28`, or `k(L) ≥ 7` and `|L| < 39`,
or `k(L) ≥ 8` and `|L| < 60`, every row meets `L` in at most 2 (hence 0 or 2) qubits. -/
theorem card_inter_row_le_two (hdeg : ∀ q ∈ L, (univ.filter fun i => q ∈ rows i).card = 3)
    (hL : ∀ i, Even (L ∩ rows i).card)
    (hsmall : (¬ HasPolygon rows L 5 ∧ L.card < 28) ∨ (¬ HasPolygon rows L 6 ∧ L.card < 39) ∨
      (¬ HasPolygon rows L 7 ∧ L.card < 60)) (i : ι) : (L ∩ rows i).card ≤ 2 := by
  by_contra hlt
  have h4 : 4 ≤ (L ∩ rows i).card := by
    obtain ⟨k, hk⟩ := hL i
    omega
  have hdeg' : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card :=
    fun q hq => (hdeg q hq).ge
  rcases hsmall with ⟨h, hc⟩ | ⟨h, hc⟩ | ⟨h, hc⟩
  · have := card_ge_28_of_four_hits hdeg' hL h4 h
    omega
  · have := card_ge_39_of_four_hits hdeg hL h4 h
    omega
  · have := card_ge_60_of_four_hits hdeg' hL h4 h
    omega

/-- **C10-R17 (the rule, `search.cpp:190`).**  Under the hypotheses of `card_inter_row_le_two`
for the target `L ⊇ s`: a qubit `q ∉ s` on a row that already contains two selected qubits is
not in `L`. -/
theorem not_mem_of_third_hit (hdeg : ∀ q ∈ L, (univ.filter fun i => q ∈ rows i).card = 3)
    (hL : ∀ i, Even (L ∩ rows i).card)
    (hsmall : (¬ HasPolygon rows L 5 ∧ L.card < 28) ∨ (¬ HasPolygon rows L 6 ∧ L.card < 39) ∨
      (¬ HasPolygon rows L 7 ∧ L.card < 60)) {s : Finset Q} (hs : s ⊆ L) {x y q : Q}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hq : q ∉ s) {i : ι} (hxi : x ∈ rows i)
    (hyi : y ∈ rows i) (hqi : q ∈ rows i) : q ∉ L := by
  intro hqL
  have h2 := card_inter_row_le_two hdeg hL hsmall i
  have hsub : ({x, y, q} : Finset Q) ⊆ L ∩ rows i := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_inter.2 ⟨hs hx, hxi⟩
    · exact Finset.mem_inter.2 ⟨hs hy, hyi⟩
    · exact Finset.mem_inter.2 ⟨hqL, hqi⟩
  have h3 : ({x, y, q} : Finset Q).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · rw [Finset.mem_singleton]
      rintro rfl
      exact hq hy
    · rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | rfl)
      · exact hxy h
      · exact hq hx
  have h5 := Finset.card_le_card hsub
  omega

end ThirdHit

/-! ### C6-R16, C6-R17 / C10-R15, C10-R16: cut packing and the cleaning recursion -/

/-- GF(2)-sum of the rows listed in `l`, with multiplicity (the same row may be listed
several times; `list` of `clean`). -/
def rowSum (rows : ι → Finset Q) (l : Multiset ι) : Q → ZMod 2 :=
  (l.map fun i => indicator (rows i)).sum

@[simp] theorem rowSum_zero (rows : ι → Finset Q) : rowSum rows 0 = 0 := by
  simp [rowSum]

@[simp] theorem rowSum_cons (rows : ι → Finset Q) (i : ι) (l : Multiset ι) :
    rowSum rows (i ::ₘ l) = indicator (rows i) + rowSum rows l := by
  simp [rowSum]

theorem rowSum_add (rows : ι → Finset Q) (l l' : Multiset ι) :
    rowSum rows (l + l') = rowSum rows l + rowSum rows l' := by
  simp [rowSum]

theorem rowSum_finset_sum {α : Type*} (rows : ι → Finset Q) (X : Finset α)
    (f : α → Multiset ι) : rowSum rows (∑ y ∈ X, f y) = ∑ y ∈ X, rowSum rows (f y) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rowSum_add, ih]

/-- A sum of rows is a check ("cut"): it is orthogonal to every zero-syndrome vector. -/
theorem isCheck_rowSum (rows : ι → Finset Q) (l : Multiset ι) :
    IsCheck (kerOf rows) (rowSum rows l) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [rowSum_zero]
    exact isCheck_zero _
  | cons i l ih =>
    rw [rowSum_cons]
    exact (isCheck_indicator_kerOf rows i).add ih

/-- The support of a sum of rows lies in the union of the rows. -/
theorem exists_mem_of_rowSum_ne_zero {rows : ι → Finset Q} {l : Multiset ι} {z : Q}
    (h : rowSum rows l z ≠ 0) : ∃ i ∈ l, z ∈ rows i := by
  induction l using Multiset.induction_on with
  | empty => simp at h
  | cons i l ih =>
    rw [rowSum_cons, Pi.add_apply] at h
    by_cases hz : z ∈ rows i
    · exact ⟨i, Multiset.mem_cons_self i l, hz⟩
    · have h0 : indicator (rows i) z = 0 := by simp [indicator, hz]
      rw [h0, zero_add] at h
      obtain ⟨j, hj, hzj⟩ := ih h
      exact ⟨j, Multiset.mem_cons_of_mem hj, hzj⟩

/-- **C6-R17 / C10-R16: expansion tree ("T10").**  `Clean rows Ch P c x l` says that `l` is
the list of rows of an expansion tree for the set `Ch` of charged columns, whose root carries
the row `c` and has incoming column `x` (`none` at the root of the whole tree, the artificial
port of the programs): every charged column `y` of row `c` other than the incoming one
receives exactly one child, a row `child y` through `y` that is even on the partial support
`P`, with incoming column `y` and its own expansion tree `sub y`.  The same row may occur at
several nodes. -/
inductive Clean (rows : ι → Finset Q) (Ch P : Finset Q) : ι → Option Q → Multiset ι → Prop
  | node (c : ι) (x : Option Q) (child : Q → ι) (sub : Q → Multiset ι)
      (hin : ∀ x₀, x = some x₀ → x₀ ∈ rows c)
      (hrow : ∀ y ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y), y ∈ rows (child y))
      (heven : ∀ y ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y),
        Even (P ∩ rows (child y)).card)
      (hsub : ∀ y ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y),
        Clean rows Ch P (child y) (some y) (sub y)) :
      Clean rows Ch P c x (c ::ₘ ∑ y ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y), sub y)

/-- A row without charged columns is an expansion tree on its own (first pass of `bound`). -/
theorem Clean.single (rows : ι → Finset Q) (Ch P : Finset Q) (c : ι)
    (h : rows c ∩ Ch = ∅) : Clean rows Ch P c none {c} := by
  have h1 := Clean.node (rows := rows) (Ch := Ch) (P := P) c none (fun _ => c) (fun _ => 0)
    (by simp) (by simp [h]) (by simp [h]) (by simp [h])
  simpa [h] using h1

/-- **C6-R17 / C10-R16 (the sum of an expansion tree on the charged columns).**  The sum of
the rows of an expansion tree is, on `Ch`, the indicator of the incoming column; at the root
(`x = none`) it vanishes on `Ch`. -/
theorem Clean.rowSum_apply {rows : ι → Finset Q} {Ch P : Finset Q} {c : ι} {x : Option Q}
    {l : Multiset ι} (h : Clean rows Ch P c x l) :
    ∀ z ∈ Ch, rowSum rows l z = if x = some z then 1 else 0 := by
  induction h with
  | node c x child sub hin hrow heven hsub ih =>
    intro z hz
    rw [rowSum_cons, rowSum_finset_sum, Pi.add_apply, Finset.sum_apply]
    have h1 : ∑ y ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y), rowSum rows (sub y) z
        = if z ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y) then 1 else 0 := by
      rw [Finset.sum_congr rfl (fun y hy => ih y hy z hz)]
      simp only [Option.some.injEq, Finset.sum_ite_eq']
    rw [h1]
    by_cases hzc : z ∈ rows c
    · by_cases hxz : x = some z
      · subst hxz
        have h2 : z ∉ (rows c ∩ Ch).filter (fun y => some z ≠ some y) := by
          simp
        simp only [indicator, hzc, h2, ↓reduceIte, add_zero]
      · have h2 : z ∈ (rows c ∩ Ch).filter (fun y => x ≠ some y) := by
          simp [hzc, hz, hxz]
        simp only [indicator, hzc, h2, hxz, ↓reduceIte]
        decide
    · have hxz : x ≠ some z := fun h => hzc (hin z h)
      have h2 : z ∉ (rows c ∩ Ch).filter (fun y => x ≠ some y) := by
        simp [hzc]
      simp only [indicator, hzc, h2, hxz, ↓reduceIte, add_zero]

/-- **C6-R17 / C10-R16 (parity of the sum on the partial support).**  All rows below the root
are even on `P`, so the sum of the tree has on `P` the parity of the root row. -/
theorem Clean.sum_on {rows : ι → Finset Q} {Ch P : Finset Q} {c : ι} {x : Option Q}
    {l : Multiset ι} (h : Clean rows Ch P c x l) :
    ∑ q ∈ P, rowSum rows l q = ((P ∩ rows c).card : ZMod 2) := by
  induction h with
  | node c x child sub hin hrow heven hsub ih =>
    rw [rowSum_cons, rowSum_finset_sum]
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_add_distrib, sum_indicator, Finset.sum_comm, Finset.sum_eq_zero, add_zero]
    intro y hy
    rw [ih y hy]
    exact ZMod.natCast_eq_zero_iff_even.2 (heven y hy)

/-- **C6-R17 / C10-R16 (the cleaned cut).**  An expansion tree whose root row is odd on the
partial support `P` gives a vector that is a sum of rows (a check), is odd on `P`, and
vanishes on the charged columns. -/
theorem Clean.cut {rows : ι → Finset Q} {Ch P : Finset Q} {c : ι} {l : Multiset ι}
    (h : Clean rows Ch P c none l) (hodd : Odd (P ∩ rows c).card) :
    IsCheck (kerOf rows) (rowSum rows l) ∧ ∑ q ∈ P, rowSum rows l q = 1 ∧
      ∀ z ∈ Ch, rowSum rows l z = 0 := by
  refine ⟨isCheck_rowSum rows l, ?_, ?_⟩
  · rw [h.sum_on]
    exact ZMod.natCast_eq_one_iff_odd.2 hodd
  · intro z hz
    rw [h.rowSum_apply z hz]
    simp

/-- **C6-R16 / C10-R15: the invariant of `bound`.**  `Packed K P E Ch t`: there are `t` cuts
(checks for `K`, odd on the partial support `P`) and pairwise disjoint sets `D k ⊆ Ch` such
that the `k`-th cut is supported, outside `P` and the excluded set `E`, inside `D k`.  In the
programs `Ch` is the set of charged columns (`dirty`), `t = lb`, and `E` is the complement of
the available qubits `A` outside `P`. -/
def Packed (K : Submodule (ZMod 2) (Q → ZMod 2)) (P E Ch : Finset Q) (t : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (r : κ → Q → ZMod 2) (D : κ → Finset Q),
    Fintype.card κ = t ∧ (∀ k, IsCheck K (r k)) ∧ (∀ k, ∑ q ∈ P, r k q = 1) ∧
    (∀ k k', k ≠ k' → Disjoint (D k) (D k')) ∧
    (∀ k q, q ∉ P → q ∉ E → r k q ≠ 0 → q ∈ D k) ∧ (∀ k, D k ⊆ Ch)

theorem Packed.zero (K : Submodule (ZMod 2) (Q → ZMod 2)) (P E : Finset Q) :
    Packed K P E ∅ 0 :=
  ⟨Empty, inferInstance, fun k => k.elim, fun k => k.elim, by simp, fun k => k.elim,
    fun k => k.elim, fun k => k.elim, fun k => k.elim, fun k => k.elim⟩

theorem Packed.mono {K : Submodule (ZMod 2) (Q → ZMod 2)} {P E Ch Ch' : Finset Q} {t : ℕ}
    (h : Packed K P E Ch t) (hCh : Ch ⊆ Ch') : Packed K P E Ch' t := by
  obtain ⟨κ, inst, r, D, hcard, hr, hodd, hdisj, hcov, hsub⟩ := h
  exact ⟨κ, inst, r, D, hcard, hr, hodd, hdisj, hcov, fun k => (hsub k).trans hCh⟩

/-- **C6-R16 / C10-R15 (the prune `lb > left`).**  `t` packed cuts cost `t` further qubits:
a zero-syndrome `v ⊇ P` avoiding `E` has weight at least `|P| + t`.  (This is the shared
`card_add_card_le_wt_of_disjoint_odd_cuts`.) -/
theorem Packed.card_le {K : Submodule (ZMod 2) (Q → ZMod 2)} {P E Ch : Finset Q} {t : ℕ}
    (h : Packed K P E Ch t) {v : Q → ZMod 2} (hv : v ∈ K) (hP : P ⊆ supp v)
    (hE : ∀ q ∈ E, v q = 0) : P.card + t ≤ wt v := by
  obtain ⟨κ, inst, r, D, hcard, hr, hodd, hdisj, hcov, -⟩ := h
  rw [← hcard]
  refine card_add_card_le_wt_of_disjoint_odd_cuts hv r hr hP hE hodd ?_
  intro k k' hkk q hqP hqE hrk
  by_contra hrk'
  exact Finset.disjoint_left.1 (hdisj k k' hkk) (hcov k q hqP hqE hrk) (hcov k' q hqP hqE hrk')

/-- **C6-R16, C6-R17 / C10-R15, C10-R16 (one more cut).**  A check `w` that is odd on `P`
and vanishes on the charged columns (outside `P ∪ E`) can be added to the packing; the new
charged set `Ch'` may be any superset of `Ch` containing the support of `w` outside `P ∪ E`
(charging more than necessary is allowed). -/
theorem Packed.add {K : Submodule (ZMod 2) (Q → ZMod 2)} {P E Ch Ch' : Finset Q} {t : ℕ}
    (h : Packed K P E Ch t) {w : Q → ZMod 2} (hw : IsCheck K w) (hodd : ∑ q ∈ P, w q = 1)
    (hvan : ∀ z ∈ Ch, z ∉ P → z ∉ E → w z = 0) (hCh : Ch ⊆ Ch')
    (hcov : ∀ q, q ∉ P → q ∉ E → w q ≠ 0 → q ∈ Ch') : Packed K P E Ch' (t + 1) := by
  classical
  obtain ⟨κ, inst, r, D, hcard, hr, hoddr, hdisj, hcovr, hsub⟩ := h
  refine ⟨Option κ, inferInstance, fun o => o.elim w r, fun o => o.elim (Ch' \ Ch) D,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_option, hcard]
  · rintro (_ | k)
    · exact hw
    · exact hr k
  · rintro (_ | k)
    · exact hodd
    · exact hoddr k
  · rintro (_ | k) (_ | k') hne
    · exact absurd rfl hne
    · exact Finset.disjoint_left.2 fun q hq hq' => (Finset.mem_sdiff.1 hq).2 (hsub k' hq')
    · exact Finset.disjoint_left.2 fun q hq hq' => (Finset.mem_sdiff.1 hq').2 (hsub k hq)
    · exact hdisj k k' (fun h => hne (congrArg some h))
  · rintro (_ | k) q hqP hqE hrq
    · exact Finset.mem_sdiff.2 ⟨hcov q hqP hqE hrq, fun hqCh => hrq (hvan q hqCh hqP hqE)⟩
    · exact hcovr k q hqP hqE hrq
  · rintro (_ | k)
    · exact Finset.sdiff_subset
    · exact (hsub k).trans hCh

/-- **C6-R16 / C10-R15 (first pass of `bound`).**  An odd row none of whose charged columns
is available (`dirty[c] = 0`) is one more cut; afterwards its available qubits are charged
(`allocate`). -/
theorem Packed.add_row {rows : ι → Finset Q} {P E Ch Ch' : Finset Q} {t : ℕ}
    (h : Packed (kerOf rows) P E Ch t) {c : ι} (hodd : Odd (P ∩ rows c).card)
    (hclean : ∀ z ∈ rows c, z ∈ Ch → z ∈ P ∨ z ∈ E) (hCh : Ch ⊆ Ch')
    (hcov : ∀ q ∈ rows c, q ∉ P → q ∉ E → q ∈ Ch') :
    Packed (kerOf rows) P E Ch' (t + 1) := by
  refine h.add (isCheck_indicator_kerOf rows c) ?_ ?_ hCh ?_
  · rw [sum_indicator]
    exact ZMod.natCast_eq_one_iff_odd.2 hodd
  · intro z hz hzP hzE
    by_contra hne
    rcases hclean z (indicator_ne_zero.1 hne) hz with h' | h'
    · exact hzP h'
    · exact hzE h'
  · intro q hqP hqE hq
    exact hcov q (indicator_ne_zero.1 hq) hqP hqE

/-- **C6-R17 / C10-R16 (second pass of `bound`).**  A successful `clean` from an odd row `c`
leaves in `l` the rows of an expansion tree; this is one more cut, and afterwards the
available qubits of all listed rows are charged (`allocate(list[i])`; any `Ch' ⊇ Ch`
containing them will do). -/
theorem Packed.add_clean {rows : ι → Finset Q} {P E Ch Ch' : Finset Q} {t : ℕ}
    (h : Packed (kerOf rows) P E Ch t) {c : ι} {l : Multiset ι}
    (hcl : Clean rows Ch P c none l) (hodd : Odd (P ∩ rows c).card) (hCh : Ch ⊆ Ch')
    (hcov : ∀ i ∈ l, ∀ q ∈ rows i, q ∉ P → q ∉ E → q ∈ Ch') :
    Packed (kerOf rows) P E Ch' (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := hcl.cut hodd
  refine h.add h1 h2 (fun z hz _ _ => h3 z hz) hCh ?_
  intro q hqP hqE hq
  obtain ⟨i, hi, hqi⟩ := exists_mem_of_rowSum_ne_zero hq
  exact hcov i hi q hqi hqP hqE

/-! ### C10-R18: the child-budget rule -/

/-- **C10-R18 ("T12").**  At a node with `t` packed cuts, let `q ∉ P` be a qubit of the
zero-syndrome vector `v ⊇ P`, and let `ρ j` (`j : κ`) be checks through `q` that are even on
`P`, pairwise meet only in `q`, and avoid the charged columns other than `q` (everything
outside `P ∪ E`).  Then `v` has at least `(t - [q ∈ Ch]) + |κ|` qubits besides `P ∪ {q}`. -/
theorem Packed.child_budget {K : Submodule (ZMod 2) (Q → ZMod 2)} {P E Ch : Finset Q} {t : ℕ}
    (h : Packed K P E Ch t) {v : Q → ZMod 2} (hv : v ∈ K) (hP : P ⊆ supp v)
    (hE : ∀ q ∈ E, v q = 0) {q : Q} (hqP : q ∉ P) (hqv : v q ≠ 0)
    {κ : Type*} [Fintype κ] (ρ : κ → Q → ZMod 2) (hρ : ∀ j, IsCheck K (ρ j))
    (hρeven : ∀ j, ∑ p ∈ P, ρ j p = 0) (hρq : ∀ j, ρ j q ≠ 0)
    (hρdisj : ∀ j j', j ≠ j' → ∀ z, z ≠ q → z ∉ P → z ∉ E → ρ j z ≠ 0 → ρ j' z = 0)
    (hρCh : ∀ j z, z ∈ Ch → z ≠ q → z ∉ P → z ∉ E → ρ j z = 0) :
    P.card + 1 + (t - (if q ∈ Ch then 1 else 0)) + Fintype.card κ ≤ wt v := by
  classical
  obtain ⟨κ0, inst, r, D, hcard, hr, hodd, hdisj, hcov, hsub⟩ := h
  have hqE : q ∉ E := fun hq => hqv (hE q hq)
  have hrq : ∀ k, q ∉ D k → r k q = 0 := by
    intro k hk
    by_contra hne
    exact hk (hcov k q hqP hqE hne)
  have hmain := card_add_card_le_wt_of_disjoint_odd_cuts hv
    (ι := {k : κ0 // q ∉ D k} ⊕ κ) (fun o => Sum.elim (fun k => r k.1) ρ o)
    (by
      rintro (k | j)
      · exact hr k.1
      · exact hρ j)
    (P := insert q P) (E := E)
    (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact mem_supp.2 hqv
      · exact hP hz)
    hE
    (by
      rintro (k | j)
      · rw [Finset.sum_insert hqP]
        show r k.1 q + ∑ p ∈ P, r k.1 p = 1
        rw [hrq k.1 k.2, hodd k.1, zero_add]
      · rw [Finset.sum_insert hqP]
        show ρ j q + ∑ p ∈ P, ρ j p = 1
        rw [hρeven j, add_zero]
        exact zmod2_ne_zero.1 (hρq j))
    (by
      rintro (k | j) (k' | j') hne z hzP hzE hz
      · show r k'.1 z = 0
        by_contra hz'
        have hzP' : z ∉ P := fun h => hzP (Finset.mem_insert_of_mem h)
        exact Finset.disjoint_left.1 (hdisj k.1 k'.1 (fun h => hne (congrArg Sum.inl
          (Subtype.ext h)))) (hcov k.1 z hzP' hzE hz) (hcov k'.1 z hzP' hzE hz')
      · show ρ j' z = 0
        have hzP' : z ∉ P := fun h => hzP (Finset.mem_insert_of_mem h)
        have hzq : z ≠ q := fun h => hzP (h ▸ Finset.mem_insert_self q P)
        exact hρCh j' z (hsub k.1 (hcov k.1 z hzP' hzE hz)) hzq hzP' hzE
      · show r k'.1 z = 0
        by_contra hz'
        have hzP' : z ∉ P := fun h => hzP (Finset.mem_insert_of_mem h)
        have hzq : z ≠ q := fun h => hzP (h ▸ Finset.mem_insert_self q P)
        exact hz (hρCh j z (hsub k'.1 (hcov k'.1 z hzP' hzE hz')) hzq hzP' hzE)
      · show ρ j' z = 0
        have hzP' : z ∉ P := fun h => hzP (Finset.mem_insert_of_mem h)
        have hzq : z ≠ q := fun h => hzP (h ▸ Finset.mem_insert_self q P)
        exact hρdisj j j' (fun h => hne (congrArg Sum.inr h)) z hzq hzP' hzE hz)
  have h1 : Fintype.card {k : κ0 // q ∉ D k}
      = Fintype.card κ0 - Fintype.card {k : κ0 // q ∈ D k} := Fintype.card_subtype_compl _
  have h2 : Fintype.card {k : κ0 // q ∈ D k} ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.2
    refine ⟨fun a b => Subtype.ext ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj a.1 b.1 hne) a.2 b.2
  have h3 : q ∉ Ch → Fintype.card {k : κ0 // q ∈ D k} = 0 := by
    intro hq
    exact Fintype.card_eq_zero_iff.2 ⟨fun a => hq (hsub a.1 a.2)⟩
  rw [Fintype.card_sum, Finset.card_insert_of_notMem hqP, h1, hcard] at hmain
  split_ifs with hq
  · omega
  · have := h3 hq
    omega

/-- **C10-R18 (`withinChildBudget`, `search.cpp:201-212`).**  Rows version: `J` is a set of
rows through `q` that are even on `P` and contain no charged column other than `q`
(`idx < 0` and `!(mask & ~bit)`); under H3 they pairwise meet only in `q`.  Then a target
`v ⊇ P ∪ {q}` has at least `(t - [q ∈ Ch]) + |J|` further qubits, so the child `q` can be
skipped unless `t + |J| - [q ∈ Ch] < left`. -/
theorem child_budget_rows {rows : ι → Finset Q} (hsq : SquareFree rows) {P E Ch : Finset Q}
    {t : ℕ} (h : Packed (kerOf rows) P E Ch t) {v : Q → ZMod 2} (hv : v ∈ kerOf rows)
    (hP : P ⊆ supp v) (hE : ∀ q ∈ E, v q = 0) {q : Q} (hqP : q ∉ P) (hqv : v q ≠ 0)
    (J : Finset ι) (hJq : ∀ j ∈ J, q ∈ rows j) (hJeven : ∀ j ∈ J, Even (P ∩ rows j).card)
    (hJCh : ∀ j ∈ J, ∀ z ∈ rows j, z ∈ Ch → z = q) :
    P.card + 1 + (t - (if q ∈ Ch then 1 else 0)) + J.card ≤ wt v := by
  have h1 := h.child_budget hv hP hE hqP hqv (κ := {j // j ∈ J})
    (fun j => indicator (rows j.1)) (fun j => isCheck_indicator_kerOf rows j.1)
    (fun j => by
      rw [sum_indicator]
      exact ZMod.natCast_eq_zero_iff_even.2 (hJeven j.1 j.2))
    (fun j => indicator_ne_zero.2 (hJq j.1 j.2))
    (by
      intro j j' hne z hzq _ _ hz
      by_contra hz'
      exact hzq (hsq j.1 j'.1 (fun h => hne (Subtype.ext h)) z q (indicator_ne_zero.1 hz)
        (indicator_ne_zero.1 hz') (hJq j.1 j.2) (hJq j'.1 j'.2)))
    (by
      intro j z hzCh hzq _ _
      by_contra hz
      exact hzq (hJCh j.1 j.2 z (indicator_ne_zero.1 hz) hzCh))
  simpa using h1

/-! ### C6-R5, C6-R12 / C10-R4, C10-R11: the shift acts on polygons; the root modulo symmetry -/

/-- `σ` permutes the rows: some permutation `τ` of the row indices satisfies
`σ (rows i) = rows (τ i)`.  Then `(σ, τ)` is an automorphism of the Tanner graph. -/
def PermutesRows (rows : ι → Finset Q) (σ : Equiv.Perm Q) : Prop :=
  ∃ τ : Equiv.Perm ι, ∀ i q, σ q ∈ rows (τ i) ↔ q ∈ rows i

theorem permutesRows_symm {rows : ι → Finset Q} {σ : Equiv.Perm Q}
    (h : PermutesRows rows σ) : PermutesRows rows σ.symm := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ.symm, fun i q => ?_⟩
  have h1 := hτ (τ.symm i) (σ.symm q)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- Under H3, rows with at least two qubits are pairwise different sets (H1: row weight 6
resp. 10). -/
theorem rows_injective_of_squareFree {rows : ι → Finset Q} (hsq : SquareFree rows)
    (h2 : ∀ i, 2 ≤ (rows i).card) : Function.Injective rows := by
  intro i j hij
  by_contra hne
  obtain ⟨q, hq, q', hq', hqq⟩ := Finset.one_lt_card.1 (h2 i)
  exact hqq (hsq i j hne q q' hq (hij ▸ hq) hq' (hij ▸ hq'))

/-- H4 in the form tested by the scripts (the set of rows is mapped onto itself) gives a
permutation of the row indices, when different indices carry different rows. -/
theorem permutesRows_of_mapsRows [Finite ι] {rows : ι → Finset Q}
    (hinj : Function.Injective rows) {σ : Equiv.Perm Q} (h : MapsRows σ rows rows) :
    PermutesRows rows σ := by
  choose τ0 hτ0 using h.1
  have hτinj : Function.Injective τ0 := by
    intro i i' hii
    apply hinj
    have h1 := hτ0 i
    rw [hii, hτ0 i'] at h1
    exact (Finset.map_injective σ.toEmbedding h1).symm
  refine ⟨Equiv.ofBijective τ0 (Finite.injective_iff_bijective.1 hτinj), ?_⟩
  intro i q
  show σ q ∈ rows (τ0 i) ↔ q ∈ rows i
  rw [hτ0 i]
  exact Finset.mem_map' σ.toEmbedding

/-- **C6-R5 / C10-R4 (polygons are transported).**  If `σ` permutes the rows and maps `L`
into `L'`, a polygon inside `L` is mapped to a polygon inside `L'` of the same size, whose
qubits are the images of the qubits, and which is chordless if the original is. -/
theorem exists_cycle_of_permutesRows {rows : ι → Finset Q} {σ : Equiv.Perm Q}
    (hσ : PermutesRows rows σ) {L L' : Finset Q} (hLL : ∀ q ∈ L, σ q ∈ L') {x : Q ⊕ ι}
    {c : (tanner rows L).Walk x x} (hc : c.IsCycle) :
    ∃ (y : Q ⊕ ι) (c' : (tanner rows L').Walk y y), c'.IsCycle ∧ c'.length = c.length ∧
      qubitsOf c' = (qubitsOf c).map σ.toEmbedding ∧ (Chordless rows c → Chordless rows c') := by
  obtain ⟨τ, hτ⟩ := hσ
  let f : tanner rows L →g tanner rows L' :=
    ⟨Sum.map σ τ, by
      rintro (q | i) (q' | i') h
      · exact h
      · exact ⟨hLL q h.1, (hτ i' q).2 h.2⟩
      · exact ⟨hLL q' h.1, (hτ i q').2 h.2⟩
      · exact h⟩
  have hinj : Function.Injective f := Sum.map_injective.2 ⟨σ.injective, τ.injective⟩
  refine ⟨f x, c.map f, (SimpleGraph.Walk.isCycle_map_iff_of_injective hinj).2 hc, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_map]
  · ext q
    rw [mem_qubitsOf, SimpleGraph.Walk.support_map, List.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, hfa⟩
      rcases a with q0 | i
      · exact ⟨q0, mem_qubitsOf.2 ha, Sum.inl.inj hfa⟩
      · exact (Sum.inr_ne_inl hfa).elim
    · rintro ⟨q0, hq0, rfl⟩
      exact ⟨Sum.inl q0, mem_qubitsOf.1 hq0, rfl⟩
  · intro hch e q q' hne hq hq' hqe hq'e
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hq hq'
    obtain ⟨a, ha, hfa⟩ := hq
    obtain ⟨a', ha', hfa'⟩ := hq'
    rcases a with q0 | i0
    · rcases a' with q0' | i0'
      · have h1 : σ q0 = q := Sum.inl.inj hfa
        have h2 : σ q0' = q' := Sum.inl.inj hfa'
        have h3 : q0 ∈ rows (τ.symm e) := by
          have h := hτ (τ.symm e) q0
          rw [Equiv.apply_symm_apply, h1] at h
          exact h.1 hqe
        have h4 : q0' ∈ rows (τ.symm e) := by
          have h := hτ (τ.symm e) q0'
          rw [Equiv.apply_symm_apply, h2] at h
          exact h.1 hq'e
        have h5 : q0 ≠ q0' := fun h => hne (by rw [← h1, ← h2, h])
        obtain ⟨e1, e2⟩ := hch (τ.symm e) q0 q0' h5 ha ha' h3 h4
        rw [SimpleGraph.Walk.edges_map]
        have h6 : s(Sum.inl q, Sum.inr e)
            = Sym2.map f s(Sum.inl q0, Sum.inr (τ.symm e)) := by
          show s(Sum.inl q, Sum.inr e) = s(Sum.inl (σ q0), Sum.inr (τ (τ.symm e)))
          rw [h1, Equiv.apply_symm_apply]
        have h7 : s(Sum.inr e, Sum.inl q')
            = Sym2.map f s(Sum.inr (τ.symm e), Sum.inl q0') := by
          show s(Sum.inr e, Sum.inl q') = s(Sum.inr (τ (τ.symm e)), Sum.inl (σ q0'))
          rw [h2, Equiv.apply_symm_apply]
        rw [h6, h7]
        exact ⟨List.mem_map.2 ⟨_, e1, rfl⟩, List.mem_map.2 ⟨_, e2, rfl⟩⟩
      · exact (Sum.inr_ne_inl hfa').elim
    · exact (Sum.inr_ne_inl hfa).elim

/-- **C6-R5 / C10-R4 (`k(σ(L)) = k(L)`).** -/
theorem hasPolygon_map_iff {rows : ι → Finset Q} {σ : Equiv.Perm Q}
    (hσ : PermutesRows rows σ) (L : Finset Q) (k : ℕ) :
    HasPolygon rows (L.map σ.toEmbedding) k ↔ HasPolygon rows L k := by
  constructor
  · rintro ⟨x, c, hc, hl⟩
    obtain ⟨y, c', hc', hl', -⟩ := exists_cycle_of_permutesRows (permutesRows_symm hσ)
      (L' := L) (fun q hq => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.1 hq
        simpa using hq0) hc
    exact ⟨y, c', hc', by omega⟩
  · rintro ⟨x, c, hc, hl⟩
    obtain ⟨y, c', hc', hl', -⟩ := exists_cycle_of_permutesRows hσ
      (L' := L.map σ.toEmbedding) (fun q hq => Finset.mem_map.2 ⟨q, hq, rfl⟩) hc
    exact ⟨y, c', hc', by omega⟩

/-- Among the cycles of a graph that has one, there is a shortest. -/
theorem exists_shortest_cycle {V : Type*} {G : SimpleGraph V} {x : V} (c : G.Walk x x)
    (hc : c.IsCycle) :
    ∃ (y : V) (c' : G.Walk y y), c'.IsCycle ∧ c'.length ≤ c.length ∧
      ∀ (z : V) (c'' : G.Walk z z), c''.IsCycle → c'.length ≤ c''.length := by
  classical
  have hex : ∃ n, ∃ (y : V) (c' : G.Walk y y), c'.IsCycle ∧ c'.length = n :=
    ⟨c.length, x, c, hc, rfl⟩
  obtain ⟨y, c', hc', hlen⟩ := Nat.find_spec hex
  refine ⟨y, c', hc', ?_, ?_⟩
  · rw [hlen]
    exact Nat.find_min' hex ⟨x, c, hc, rfl⟩
  · intro z c'' hc''
    rw [hlen]
    exact Nat.find_min' hex ⟨z, c'', hc'', rfl⟩

theorem Chordless.mapLe {rows : ι → Finset Q} {L L' : Finset Q} (h : L ⊆ L') {x : Q ⊕ ι}
    {c : (tanner rows L).Walk x x} (hch : Chordless rows c) :
    Chordless rows (c.mapLe (tanner_mono rows h)) := by
  intro e q q' hne hq hq' hqe hq'e
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hq hq'
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
  exact hch e q q' hne hq hq' hqe hq'e

/-- **C6-R12 / C10-R11 ("T7", canonical name).**  A finite nonempty set of names of an orbit
has a least element; an enumeration that generates every name and keeps the names that are
least in their orbit keeps (at least) this one. -/
theorem exists_least_name {α : Type*} [LinearOrder α] (N : Finset α) (hN : N.Nonempty) :
    ∃ n ∈ N, ∀ m ∈ N, n ≤ m :=
  ⟨N.min' hN, N.min'_mem hN, fun m hm => N.min'_le m hm⟩

/-- **The root of the search, composed with all the other normalisations (completeness
theorem, steps 1–6; section 5.8 of the rule catalogue; an instance of the shared
`exists_lexMin_normalized`).**

Hypotheses and their origin:
* `hK`: the rows are syndrome rows of the sector (`K = kerOf rows` in the programs);
* `hsq`: H3;
* `G`, `hG`, `hρ`, `hperm`: the shift group `⟨σ⟩`; every element is a symmetry of the sector
  (`isAut_of_mapsRows`), preserves the tie-break (`blockWt_permute` with `shift_lt_iff`) and
  permutes the rows (`permutesRows_of_mapsRows`);
* `hshort`: every nonempty zero-syndrome set of weight `≤ W` contains a polygon with at most
  `gmax` qubits (`hasPolygon_of_card_lt_mooreCubic`, C6-R8–R10);
* `hRoots`: the root enumeration is complete modulo `G`: for every chordless polygon of the
  full Tanner graph with at most `gmax` qubits, some `σ ∈ G` maps its qubit set to an
  enumerated root (C6-R12 / C10-R11; this is the statement about the enumeration code and
  stays a hypothesis).

Conclusion: if a logical of weight `≤ W` exists, there are a logical `v` of weight `≤ W` and
an enumerated root `R` such that simultaneously `v` is a lexicographic minimum (so C6-R6,
C6-R7 apply), `R ⊆ supp v`, and no polygon inside `supp v` has fewer qubits than `R`
(`k(supp v) = |R| = seedG`, which is what C6-R15 and C10-R17 use). -/
theorem exists_lexMin_rooted {C : Sector Q} (rows : ι → Finset Q) (hK : C.K ≤ kerOf rows)
    (hsq : SquareFree rows) (ρ : (Q → ZMod 2) → ℕ) (G : Set (Equiv.Perm Q)) (hGne : G.Nonempty)
    (hG : ∀ σ ∈ G, C.IsAut σ) (hρ : ∀ σ ∈ G, ∀ x, ρ (permute σ x) = ρ x)
    (hperm : ∀ σ ∈ G, PermutesRows rows σ) {W gmax : ℕ}
    (hshort : ∀ L : Finset Q, L.Nonempty → (∀ i, Even (L ∩ rows i).card) → L.card ≤ W →
      HasPolygon rows L gmax)
    (Roots : Set (Finset Q))
    (hRoots : ∀ (x : Q ⊕ ι) (c : (tanner rows univ).Walk x x), c.IsCycle → Chordless rows c →
      c.length ≤ 2 * gmax → ∃ σ ∈ G, (qubitsOf c).map σ.toEmbedding ∈ Roots)
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsCostMin (Sector.lexCost ρ) v ∧ wt v ≤ W ∧ ∃ R ∈ Roots, R ⊆ supp v ∧
      ∀ (x : Q ⊕ ι) (c : (tanner rows (supp v)).Walk x x), c.IsCycle → 2 * R.card ≤ c.length := by
  have hGood : ∀ v, C.IsLogical v → ∃ σ ∈ G, (wt (permute σ v) ≤ W → ∃ R ∈ Roots,
      R ⊆ supp (permute σ v) ∧ ∀ (x : Q ⊕ ι) (c : (tanner rows (supp (permute σ v))).Walk x x),
        c.IsCycle → 2 * R.card ≤ c.length) := by
    intro v hv
    by_cases hwt : wt v ≤ W
    · have hne : (supp v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        exact hv.ne_zero (eq_zero_of_supp_eq_empty h0)
      have hcl : ∀ i, Even (supp v ∩ rows i).card := (mem_kerOf_iff rows v).1 (hK hv.1)
      obtain ⟨x0, c0, hc0, hl0⟩ := hshort (supp v) hne hcl hwt
      obtain ⟨x, c, hc, hlc, hmin⟩ := exists_shortest_cycle c0 hc0
      have hch := chordless_of_shortest hsq hc hmin
      have hsubU : supp v ⊆ univ := Finset.subset_univ _
      obtain ⟨σ, hσG, hσR⟩ := hRoots x (c.mapLe (tanner_mono rows hsubU)) (hc.mapLe _)
        (hch.mapLe hsubU) (by rw [SimpleGraph.Walk.length_mapLe]; omega)
      have hqu : qubitsOf (c.mapLe (tanner_mono rows hsubU)) = qubitsOf c := by
        unfold qubitsOf
        rw [SimpleGraph.Walk.support_mapLe_eq_support]
      rw [hqu] at hσR
      refine ⟨σ, hσG, fun _ => ⟨(qubitsOf c).map σ.toEmbedding, hσR, ?_, ?_⟩⟩
      · intro q hq
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.1 hq
        rw [mem_supp]
        show permute σ v (σ q0) ≠ 0
        rw [permute_apply]
        exact mem_supp.1 (mem_of_inl_mem_support_cycle hc (mem_qubitsOf.1 hq0))
      · intro y c2 hc2
        obtain ⟨z, c3, hc3, hl3, -⟩ := exists_cycle_of_permutesRows
          (permutesRows_symm (hperm σ hσG)) (L' := supp v) (fun q hq => by
            rw [mem_supp] at hq ⊢
            exact hq) hc2
        have h1 := hmin z c3 hc3
        have h2 := two_mul_card_qubitsOf hc
        rw [Finset.card_map]
        omega
    · obtain ⟨σ, hσ⟩ := hGne
      refine ⟨σ, hσ, fun h' => ?_⟩
      rw [wt_permute] at h'
      exact absurd h' hwt
  obtain ⟨v, hv, hgood, hw⟩ := Sector.exists_lexMin_normalized ρ G hG hρ
    (fun v => wt v ≤ W → ∃ R ∈ Roots, R ⊆ supp v ∧
      ∀ (x : Q ⊕ ι) (c : (tanner rows (supp v)).Walk x x), c.IsCycle → 2 * R.card ≤ c.length)
    hGood h
  exact ⟨v, hv, hw, hgood hw⟩

/-- `exists_lexMin_rooted` for column degree ≥ 3 with the threshold of the programs:
`W < M(gmax + 1)` (code6: `W = 40`, `gmax = 8`; code10: `W = 30`, `gmax = 8`). -/
theorem exists_lexMin_rooted_cubic [Fintype ι] {C : Sector Q} (rows : ι → Finset Q)
    (hK : C.K ≤ kerOf rows) (hdeg : ∀ q, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hsq : SquareFree rows) (ρ : (Q → ZMod 2) → ℕ) (G : Set (Equiv.Perm Q)) (hGne : G.Nonempty)
    (hG : ∀ σ ∈ G, C.IsAut σ) (hρ : ∀ σ ∈ G, ∀ x, ρ (permute σ x) = ρ x)
    (hperm : ∀ σ ∈ G, PermutesRows rows σ) {W gmax : ℕ} (hW : W < mooreCubic (gmax + 1))
    (Roots : Set (Finset Q))
    (hRoots : ∀ (x : Q ⊕ ι) (c : (tanner rows univ).Walk x x), c.IsCycle → Chordless rows c →
      c.length ≤ 2 * gmax → ∃ σ ∈ G, (qubitsOf c).map σ.toEmbedding ∈ Roots)
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsCostMin (Sector.lexCost ρ) v ∧ wt v ≤ W ∧ ∃ R ∈ Roots, R ⊆ supp v ∧
      ∀ (x : Q ⊕ ι) (c : (tanner rows (supp v)).Walk x x), c.IsCycle → 2 * R.card ≤ c.length :=
  exists_lexMin_rooted rows hK hsq ρ G hGne hG hρ hperm
    (fun L hne hcl hcard =>
      hasPolygon_of_card_lt_mooreCubic (fun q _ => hdeg q) hsq hcl hne gmax (by omega))
    Roots hRoots h

/-! ### C6-R12 / C10-R11: the return-arc prune of the root enumeration -/

/-- A walk of the Tanner graph between two qubits projects to a walk of the qubit graph of
at most half the length. -/
theorem exists_qubitGraph_walk_of_tanner_walk {rows : ι → Finset Q} {L : Finset Q} :
    ∀ (n : ℕ) {a b : Q} (w : (tanner rows L).Walk (Sum.inl a) (Sum.inl b)), w.length = n →
      ∃ w' : (qubitGraph rows L).Walk a b, 2 * w'.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b w hw
    cases w with
    | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | @cons _ m _ h1 w1 =>
      rcases m with a1 | i
      · exact absurd h1 tanner_adj_inl_inl
      · cases w1 with
        | @cons _ m2 _ h2 w2 =>
          rcases m2 with a2 | i2
          · simp only [SimpleGraph.Walk.length_cons] at hw
            obtain ⟨w', hw'⟩ := ih w2.length (by omega) w2 rfl
            by_cases haa : a = a2
            · subst haa
              exact ⟨w', by omega⟩
            · have hadj : (qubitGraph rows L).Adj a a2 := ⟨haa, h1.1, h2.1, i, h1.2, h2.2⟩
              refine ⟨SimpleGraph.Walk.cons hadj w', ?_⟩
              simp only [SimpleGraph.Walk.length_cons]
              omega
          · exact absurd h2 tanner_adj_inr_inr

/-- **C6-R12 / C10-R11 (return-arc inequality, `cycles.cpp:95`, `search.cpp:271`).**  On a
polygon through the root `r`, traversed from `r`, the vertex at Tanner position `n` (the
`(n/2)`-th qubit) is joined to `r` in the qubit graph by a walk of at most
`(length - n) / 2` edges: its distance to the root is at most the number of qubits still to
come plus one.  So the test `size + dist ≤ gmax` never rejects a prefix of a polygon with at
most `gmax` qubits. -/
theorem return_arc {rows : ι → Finset Q} {L : Finset Q} {r p : Q}
    (c : (tanner rows L).Walk (Sum.inl r) (Sum.inl r)) {n : ℕ}
    (hn : c.getVert n = Sum.inl p) :
    ∃ w : (qubitGraph rows L).Walk p r, 2 * w.length ≤ c.length - n := by
  have h1 : ((c.drop n).copy hn rfl).length = c.length - n := by
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
  exact exists_qubitGraph_walk_of_tanner_walk _ ((c.drop n).copy hn rfl) h1

/-! ### C6-R1 / C10-R1: the square-free test of the preparation scripts -/

/-- **C6-R1 / C10-R1 (the H3 test, `prep_cert.py:38-40`, `prepare.py:39`).**  Let every row
have `ω` qubits and every qubit lie on `c` rows.  If for every qubit `q` the rows through `q`
cover exactly `1 + c (ω - 1)` qubits (16 for `c = 3, ω = 6`; 28 for `c = 3, ω = 10`), then two
distinct rows share at most one qubit. -/
theorem squareFree_of_union_card [Fintype ι] [DecidableEq ι] (rows : ι → Finset Q) {ω c : ℕ}
    (hrow : ∀ i, (rows i).card = ω) (hdeg : ∀ q, (univ.filter fun i => q ∈ rows i).card = c)
    (hunion : ∀ q, ((univ.filter fun i => q ∈ rows i).biUnion rows).card = 1 + c * (ω - 1)) :
    SquareFree rows := by
  intro i j hij q q' hqi hqj hq'i hq'j
  by_contra hqq
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, I = univ.filter fun i => q ∈ rows i := ⟨_, rfl⟩
  have hiI : i ∈ I := by rw [hI]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hqi⟩
  have hjI : j ∈ I := by rw [hI]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hqj⟩
  have hIc : I.card = c := by rw [hI]; exact hdeg q
  have hU := hunion q
  rw [← hI] at hU
  -- the union is `{q}` together with the rows with `q` removed
  have hsub : I.biUnion rows ⊆ insert q
      ((rows i).erase q ∪ (rows j).erase q ∪
        ((I.erase i).erase j).biUnion fun k => (rows k).erase q) := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.1 hz
    by_cases hzq : z = q
    · exact Finset.mem_insert.2 (Or.inl hzq)
    · refine Finset.mem_insert_of_mem ?_
      by_cases hki : k = i
      · subst hki
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzq, hzk⟩))
      · by_cases hkj : k = j
        · subst hkj
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hzq, hzk⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨k, Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hk⟩⟩,
              Finset.mem_erase.2 ⟨hzq, hzk⟩⟩)
  have he : ∀ k, q ∈ rows k → ((rows k).erase q).card = ω - 1 := by
    intro k hk
    rw [Finset.card_erase_of_mem hk, hrow k]
  have h1 : ((rows i).erase q ∪ (rows j).erase q).card + 1 ≤ (ω - 1) + (ω - 1) := by
    have h2 := Finset.card_union_add_card_inter ((rows i).erase q) ((rows j).erase q)
    have h3 : 0 < ((rows i).erase q ∩ (rows j).erase q).card :=
      Finset.card_pos.2 ⟨q', Finset.mem_inter.2
        ⟨Finset.mem_erase.2 ⟨Ne.symm hqq, hq'i⟩, Finset.mem_erase.2 ⟨Ne.symm hqq, hq'j⟩⟩⟩
    rw [he i hqi, he j hqj] at h2
    omega
  have h4 : (((I.erase i).erase j).biUnion fun k => (rows k).erase q).card
      ≤ (c - 2) * (ω - 1) := by
    calc (((I.erase i).erase j).biUnion fun k => (rows k).erase q).card
        ≤ ∑ k ∈ (I.erase i).erase j, ((rows k).erase q).card := Finset.card_biUnion_le
      _ = ∑ _k ∈ (I.erase i).erase j, (ω - 1) := by
          refine Finset.sum_congr rfl fun k hk => he k ?_
          have hkI : k ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
          rw [hI] at hkI
          exact (Finset.mem_filter.1 hkI).2
      _ = (c - 2) * (ω - 1) := by
          rw [Finset.sum_const, smul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij, hjI⟩),
            Finset.card_erase_of_mem hiI, hIc]
          rfl
  have h5 := Finset.card_le_card hsub
  have h6 := Finset.card_insert_le q ((rows i).erase q ∪ (rows j).erase q ∪
        ((I.erase i).erase j).biUnion fun k => (rows k).erase q)
  have h7 := Finset.card_union_le ((rows i).erase q ∪ (rows j).erase q)
        (((I.erase i).erase j).biUnion fun k => (rows k).erase q)
  have h8 : 2 ≤ c := by
    rw [← hIc]
    exact Finset.one_lt_card.2 ⟨i, hiI, j, hjI, hij⟩
  have h9 : c * (ω - 1) = (ω - 1) + (ω - 1) + (c - 2) * (ω - 1) := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

/-! ### C6-R3 / C10-R3: the row-space test -/

/-- **C6-R3 / C10-R3 ("T13", pivot property).**  Let `b p` (`p ∈ Piv`) be vectors with lowest
set coordinate `p` (`echelon[p]`).  A nonzero vector of their span has its lowest set
coordinate at a pivot. -/
theorem lowest_coord_mem_pivots [LinearOrder Q] (Piv : Finset Q) (b : Q → Q → ZMod 2)
    (hb1 : ∀ p ∈ Piv, b p p = 1) (hb0 : ∀ p ∈ Piv, ∀ q, q < p → b p q = 0)
    {x : Q → ZMod 2} (hx : x ∈ Submodule.span (ZMod 2) (b '' (Piv : Set Q))) {q0 : Q}
    (hq0 : x q0 ≠ 0) (hlow : ∀ q, q < q0 → x q = 0) : q0 ∈ Piv := by
  classical
  -- every element of the span is a combination with coefficients indexed by the pivots
  have hrep : ∀ y, y ∈ Submodule.span (ZMod 2) (b '' (Piv : Set Q)) →
      ∃ a : Q → ZMod 2, y = ∑ p ∈ Piv, a p • b p := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, hp, rfl⟩ := hy
      refine ⟨fun p' => if p' = p then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hne
        simp [hne]
      · intro hp'
        exact absurd (Finset.mem_coe.1 hp) hp'
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a1, rfl⟩ := hy
      obtain ⟨a2, rfl⟩ := hz
      exact ⟨a1 + a2, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul t y _ hy =>
      obtain ⟨a1, rfl⟩ := hy
      exact ⟨fun p => t * a1 p, by simp [Finset.smul_sum, mul_smul]⟩
  obtain ⟨a, rfl⟩ := hrep x hx
  have hval : ∀ q, (∑ p ∈ Piv, a p • b p) q = ∑ p ∈ Piv, a p * b p q := by
    intro q
    simp [Finset.sum_apply]
  rw [hval] at hq0
  have hT : (Piv.filter fun p => a p ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hq0
    refine Finset.sum_eq_zero fun p hp => ?_
    have hap : a p = 0 := by
      by_contra hne
      have hmem : p ∈ Piv.filter fun p => a p ≠ 0 := Finset.mem_filter.2 ⟨hp, hne⟩
      rw [hemp] at hmem
      exact absurd hmem (Finset.notMem_empty p)
    rw [hap, zero_mul]
  obtain ⟨p0, hp0, hp0min⟩ : ∃ p0 ∈ Piv.filter fun p => a p ≠ 0,
      ∀ p ∈ Piv.filter fun p => a p ≠ 0, p0 ≤ p :=
    ⟨_, Finset.min'_mem _ hT, fun p hp => Finset.min'_le _ p hp⟩
  obtain ⟨hp0P, hp0a⟩ := Finset.mem_filter.1 hp0
  -- below `p0` everything vanishes, and coordinate `p0` is set
  have hbelow : ∀ q, q < p0 → ∑ p ∈ Piv, a p * b p q = 0 := by
    intro q hq
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hap : a p = 0
    · rw [hap, zero_mul]
    · have h1 := hp0min p (Finset.mem_filter.2 ⟨hp, hap⟩)
      rw [hb0 p hp q (lt_of_lt_of_le hq h1), mul_zero]
  have hat : ∑ p ∈ Piv, a p * b p p0 = 1 := by
    rw [Finset.sum_eq_single p0]
    · rw [hb1 p0 hp0P, mul_one]
      exact zmod2_ne_zero.1 hp0a
    · intro p hp hne
      by_cases hap : a p = 0
      · rw [hap, zero_mul]
      · have h1 := hp0min p (Finset.mem_filter.2 ⟨hp, hap⟩)
        rw [hb0 p hp p0 (lt_of_le_of_ne h1 (Ne.symm hne)), mul_zero]
    · intro h
      exact absurd hp0P h
  rcases lt_trichotomy q0 p0 with h | h | h
  · exact absurd (hbelow q0 h) hq0
  · rw [h]
    exact hp0P
  · have h1 := hlow p0 h
    rw [hval, hat] at h1
    exact absurd h1 one_ne_zero

/-- **C6-R3 / C10-R3 (`nontrivial`, `cycles.cpp:64-72`, `search.cpp:61-69`).**  The scan adds
stored vectors to `x` (so it holds `x + s` with `s` in the span) and keeps the coordinates
below the scan position zero.  If it meets a set coordinate that is not a pivot, `x` is not
in the span; if it ends with zero, `x` is in the span. -/
theorem rowspace_test [LinearOrder Q] (Piv : Finset Q) (b : Q → Q → ZMod 2)
    (hb1 : ∀ p ∈ Piv, b p p = 1) (hb0 : ∀ p ∈ Piv, ∀ q, q < p → b p q = 0)
    {x s : Q → ZMod 2} (hs : s ∈ Submodule.span (ZMod 2) (b '' (Piv : Set Q))) :
    (∀ q0, (x + s) q0 ≠ 0 → (∀ q, q < q0 → (x + s) q = 0) → q0 ∉ Piv →
      x ∉ Submodule.span (ZMod 2) (b '' (Piv : Set Q))) ∧
    (x + s = 0 → x ∈ Submodule.span (ZMod 2) (b '' (Piv : Set Q))) := by
  refine ⟨fun q0 hq0 hlow hpiv hx => ?_, fun h0 => ?_⟩
  · exact hpiv (lowest_coord_mem_pivots Piv b hb1 hb0 (Submodule.add_mem _ hx hs) hq0 hlow)
  · have h1 : x = s := by
      funext q
      have h2 : x q + s q = 0 := congrFun h0 q
      have h3 : x q = x q + s q + s q := by rw [add_assoc, zmod2_add_self, add_zero]
      rw [h3, h2, zero_add]
    rw [h1]
    exact hs

/-! ### Complements: polygons counted by qubits; the tools "Lemma W" and "Lemma T" -/

theorem hasPolygon_iff_card_qubitsOf {rows : ι → Finset Q} {L : Finset Q} {k : ℕ} :
    HasPolygon rows L k ↔
      ∃ (x : Q ⊕ ι) (c : (tanner rows L).Walk x x), c.IsCycle ∧ (qubitsOf c).card ≤ k := by
  constructor
  · rintro ⟨x, c, hc, hl⟩
    have h := two_mul_card_qubitsOf hc
    exact ⟨x, c, hc, by omega⟩
  · rintro ⟨x, c, hc, hl⟩
    have h := two_mul_card_qubitsOf hc
    exact ⟨x, c, hc, by omega⟩

theorem qubitsOf_subset_of_isCycle {rows : ι → Finset Q} {L : Finset Q} {x : Q ⊕ ι}
    {c : (tanner rows L).Walk x x} (hc : c.IsCycle) : qubitsOf c ⊆ L :=
  fun _ hq => mem_of_inl_mem_support_cycle hc (mem_qubitsOf.1 hq)

/-- A nonempty zero-syndrome set (column degree ≥ 3, H3) contains a polygon, and a polygon
inside `L` has at most `|L|` qubits.  This covers the case in which the loop computing `gmax`
runs to its end without a `break` (`gmax = n`, `cycles.cpp:117`). -/
theorem hasPolygon_card [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) : HasPolygon rows L L.card := by
  have h0 : L.card < 2 ^ L.card := Nat.lt_two_pow_self
  have h1 : L.card < 1 + 3 * (2 ^ L.card - 1) := by omega
  obtain ⟨x, c, hc, -⟩ := hasPolygon_cubic_odd hdeg hsq hL hne h1
  have h2 := two_mul_card_qubitsOf hc
  have h3 := Finset.card_le_card (qubitsOf_subset_of_isCycle hc)
  exact ⟨x, c, hc, by omega⟩

/-- **Lemma W of the rule catalogue (walk form).**  A walk that never backtracks
(`w_i ≠ w_{i+2}`) and is not a path contains a cycle, of length at most the length of the
walk, on vertices of the walk.  (The proofs above do not use it: C6-R10 goes through
`Moore.exists_isCycle_of_two_paths`.) -/
theorem exists_cycle_of_nonbacktracking {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hnb : ∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2))
    (hnp : ¬ p.IsPath) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ p.length ∧
      ∀ y ∈ c.support, y ∈ p.support := by
  classical
  induction p with
  | nil => exact absurd SimpleGraph.Walk.IsPath.nil hnp
  | @cons u m v h q ih =>
    have hnbq : ∀ i, i + 2 ≤ q.length → q.getVert i ≠ q.getVert (i + 2) := by
      intro i hi
      have h1 := hnb (i + 1) (by rw [SimpleGraph.Walk.length_cons]; omega)
      exact h1
    by_cases hq : q.IsPath
    · have hu : u ∈ q.support := by
        by_contra hu
        exact hnp (hq.cons hu)
      obtain ⟨r, hr⟩ : ∃ r : G.Walk m u, r = q.takeUntil u hu := ⟨_, rfl⟩
      have hrp : r.IsPath := by rw [hr]; exact hq.takeUntil hu
      have hrlen : r.length ≤ q.length := by rw [hr]; exact q.length_takeUntil_le_length hu
      have hrsup : ∀ y ∈ r.support, y ∈ q.support := by
        intro y hy
        rw [hr] at hy
        exact q.support_takeUntil_subset_support hu hy
      have hr1 : 1 ≤ r.length → r.getVert 1 = q.getVert 1 := by
        intro h1
        rw [hr]
        exact SimpleGraph.Walk.getVert_takeUntil hu (by rw [← hr]; exact h1)
      refine ⟨u, SimpleGraph.Walk.cons h r, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨hrp, fun hedge => ?_⟩
        cases r with
        | nil => exact h.ne rfl
        | @cons _ x _ h' r' =>
          rw [SimpleGraph.Walk.edges_cons] at hedge
          rcases List.mem_cons.1 hedge with he | he
          · rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h.ne h1
            · rw [SimpleGraph.Walk.length_cons] at hrlen
              have h2 : x = q.getVert 1 := by
                rw [← hr1 (by rw [SimpleGraph.Walk.length_cons]; omega)]
                exact (SimpleGraph.Walk.getVert_zero r').symm
              have h3 : u ≠ q.getVert 1 :=
                hnb 0 (by rw [SimpleGraph.Walk.length_cons]; omega)
              exact h3 (h1.trans h2)
          · rw [SimpleGraph.Walk.cons_isPath_iff] at hrp
            exact hrp.2 (r'.snd_mem_support_of_mem_edges he)
      · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
        omega
      · intro y hy
        rw [SimpleGraph.Walk.support_cons] at hy ⊢
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hrsup y hy)
    · obtain ⟨x, c, hc, hl, hs⟩ := ih hnbq hq
      refine ⟨x, c, hc, by rw [SimpleGraph.Walk.length_cons]; omega, fun y hy => ?_⟩
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (hs y hy)

/-- **Lemma T of the rule catalogue (locally injective tree map).**  Let `φ` be a graph
homomorphism that is injective on the neighbourhood of every vertex.  If the two ends of a
path `p` of the source (in a tree: the path between two nodes, of length their tree distance)
are different and have the same image, the target has a cycle of length at most the length of
`p` inside the image of `p`.  (The proofs above do not use it: C10-R17 goes through the level
sets of `QEDVerify.Moore`.) -/
theorem exists_cycle_of_locally_injective {T X : Type*} {𝒯 : SimpleGraph T}
    {G : SimpleGraph X} (φ : 𝒯 →g G)
    (hloc : ∀ t a b, 𝒯.Adj t a → 𝒯.Adj t b → φ a = φ b → a = b) {u u' : T}
    (p : 𝒯.Walk u u') (hp : p.IsPath) (hne : u ≠ u') (heq : φ u = φ u') :
    ∃ (x : X) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ p.length ∧
      ∀ y ∈ c.support, ∃ t ∈ p.support, φ t = y := by
  have hnb : ∀ i, i + 2 ≤ (p.map φ).length →
      (p.map φ).getVert i ≠ (p.map φ).getVert (i + 2) := by
    intro i hi
    rw [SimpleGraph.Walk.length_map] at hi
    rw [SimpleGraph.Walk.getVert_map, SimpleGraph.Walk.getVert_map]
    intro h
    have h1 : 𝒯.Adj (p.getVert (i + 1)) (p.getVert i) := (p.adj_getVert_succ (by omega)).symm
    have h2 : 𝒯.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := p.adj_getVert_succ (by omega)
    have h3 := hloc _ _ _ h1 h2 h
    have h4 := hp.getVert_injOn (show i ∈ {i | i ≤ p.length} from by
      show i ≤ p.length
      omega) (show i + 2 ∈ {i | i ≤ p.length} from hi) h3
    omega
  have hnp : ¬ (p.map φ).IsPath := by
    intro hpath
    have h1 : (p.map φ).getVert 0 = (p.map φ).getVert (p.map φ).length := by
      rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
      exact heq
    have h2 := hpath.getVert_injOn (show 0 ∈ {i | i ≤ (p.map φ).length} from Nat.zero_le _)
      (show (p.map φ).length ≤ (p.map φ).length from le_refl _) h1
    rw [SimpleGraph.Walk.length_map] at h2
    exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h2.symm)
  obtain ⟨x, c, hc, hl, hs⟩ := exists_cycle_of_nonbacktracking (p.map φ) hnb hnp
  rw [SimpleGraph.Walk.length_map] at hl
  refine ⟨x, c, hc, hl, fun y hy => ?_⟩
  have h1 := hs y hy
  rw [SimpleGraph.Walk.support_map] at h1
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
  exact ⟨t, ht, rfl⟩

/-! ### C6-R12 / C10-R11: the anchor of the root (translation to residue 0) -/

/-- The `j`-fold shift keeps the fibre and advances the residue by `j`. -/
theorem shift_iterate {m : ℕ} (hm : 0 < m) (j q : ℕ) :
    (shift m)^[j] q = q / m * m + (q + j) % m := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, Nat.add_zero, Nat.div_add_mod']
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold shift
    have h1 : (q / m * m + (q + j) % m) / m = q / m := by
      rw [Nat.mul_comm (q / m) m, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm),
        add_zero]
    have h2 : (q / m * m + (q + j) % m + 1) % m = (q + (j + 1)) % m := by
      rw [Nat.add_assoc, Nat.mul_comm (q / m) m, Nat.mul_add_mod, Nat.mod_add_mod,
        Nat.add_assoc]
    rw [h1, h2]

/-- **C6-R12 / C10-R11 (anchor).**  Some power of the shift moves a given qubit `a` to the
first qubit `⌊a / m⌋ m` of its fibre, and every power of the shift keeps every qubit in its
fibre.  Applied to a qubit `a` of least fibre of a polygon: a translate of the polygon
contains the root `r = f m` of the enumeration (`cycles.cpp:122`, `search.cpp:318-326`) and
has all its qubits in fibres `≥ f` (`cycles.cpp:93`, `search.cpp:271`). -/
theorem exists_shift_iterate_anchor {m : ℕ} (hm : 0 < m) (a : ℕ) :
    ∃ j, (shift m)^[j] a = a / m * m ∧ ∀ q, (shift m)^[j] q / m = q / m := by
  refine ⟨m - a % m, ?_, fun q => ?_⟩
  · rw [shift_iterate hm]
    have h2 := Nat.mod_lt a hm
    have h3 := Nat.div_add_mod a m
    have h4 : a + (m - a % m) = m * (a / m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [h4, Nat.mul_mod_right, add_zero]
  · rw [shift_iterate hm, Nat.mul_comm (q / m) m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]

/-! ### C6-R12: the recursion `polygons` emits every chordless polygon (Lean model)

`cycles.cpp:90-113`.  This section is about a *model* of the recursion, written as an
inductive predicate; that the C++ function behaves like the model is not proved (it is a
statement about code).  The same recursion is used by code7 (`repeat.cpp`). -/

/-- A chordless polygon given by explicit sequences (rule catalogue, section 2): qubits
`q 0, …, q (k-1)` and rows `c 0, …, c (k-1)`, all distinct, with `c i ∋ q i, q (i+1)`
(indices modulo `k`), such that a row contains two of the qubits only if it is `c i` and the
qubits are `q i, q (i+1)`. -/
structure IsPolygon (rows : ι → Finset Q) (k : ℕ) (q : ℕ → Q) (c : ℕ → ι) : Prop where
  three : 3 ≤ k
  inj : ∀ i, i < k → ∀ j, j < k → q i = q j → i = j
  rows_inj : ∀ i, i < k → ∀ j, j < k → c i = c j → i = j
  mem_left : ∀ i, i < k → q i ∈ rows (c i)
  mem_right : ∀ i, i < k → q ((i + 1) % k) ∈ rows (c i)
  only : ∀ r, ∀ i, i < k → ∀ j, j < k → i ≠ j → q i ∈ rows r → q j ∈ rows r →
    (r = c i ∧ j = (i + 1) % k) ∨ (r = c j ∧ i = (j + 1) % k)

/-- **The acceptance test of `cycles.cpp:96-102` along a polygon.**  Let `q i` (`1 ≤ i < k`)
be appended to the path `q 0, …, q (i-1)` through the row `c (i-1)`.  A row `a ≠ c (i-1)`
through `q i` that contains an earlier path vertex `q j` exists only at the closing step:
then `i = k - 1`, the earlier vertex is the root `q 0`, and `a = c (k-1)`. -/
theorem IsPolygon.step_rows {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) {i j : ℕ} (hi1 : 1 ≤ i) (hi : i < k) (hji : j < i) {a : ι}
    (ha : a ≠ c (i - 1)) (hqi : q i ∈ rows a) (hqj : q j ∈ rows a) :
    i = k - 1 ∧ j = 0 ∧ a = c (k - 1) := by
  rcases h.only a i hi j (by omega) (by omega) hqi hqj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hlt : i + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    · have hik : i + 1 = k := by omega
      rw [hik, Nat.mod_self] at h2
      have e : i = k - 1 := by omega
      exact ⟨e, h2, by rw [← e]; exact h1⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at h2
    have e : j = i - 1 := by omega
    rw [e] at h1
    exact absurd h1 ha

/-- **Model of the recursion `polygons` (`cycles.cpp:90-113`).**
`Reach rows adm gmax root p last`: the search started at `root` has reached the path `p`
(most recent vertex first), the last step having used the row `last` (`lastCheck`).
`adm size x` stands for the part of the vertex filter that does not depend on the path
(`cycles.cpp:93`, `:95`), `size` being the number of path vertices before `x`.  A step
appends `x` when it is new, differs from the root, lies with the tail on a row
`c ≠ lastCheck`, no other row of `x` contains a path vertex (neither `bad` nor `end`,
`cycles.cpp:96-102`), and the recursion condition `size + 1 < gmax` of line 106 holds. -/
inductive Reach (rows : ι → Finset Q) (adm : ℕ → Q → Prop) (gmax : ℕ) (root : Q) :
    List Q → Option ι → Prop
  | start : Reach rows adm gmax root [root] none
  | step {p : List Q} {tail : Q} {last : Option ι} (c : ι) (x : Q) :
      Reach rows adm gmax root (tail :: p) last →
      last ≠ some c → tail ∈ rows c → x ∈ rows c →
      x ≠ root → x ∉ tail :: p → adm (p.length + 1) x →
      (∀ a, x ∈ rows a → a ≠ c → ∀ y ∈ tail :: p, y ∉ rows a) →
      p.length + 2 < gmax →
      Reach rows adm gmax root (x :: tail :: p) (some c)

/-- A seed is recorded (`cycles.cpp:104-105`): the last vertex `x` passes the same vertex
tests, and exactly one further row `a` of `x` meets the path (`end`); that row passes through
the root, contains exactly one path vertex, and the path has at least two vertices (the
condition `size<2||!atRoot||counts[a]!=1||end` of line 99 is false). -/
def Emitted (rows : ι → Finset Q) (adm : ℕ → Q → Prop) (gmax : ℕ) (root : Q)
    (S : Finset Q) : Prop :=
  ∃ (p : List Q) (tail : Q) (last : Option ι) (c : ι) (x : Q) (a : ι),
    Reach rows adm gmax root (tail :: p) last ∧ last ≠ some c ∧ tail ∈ rows c ∧ x ∈ rows c ∧
    x ≠ root ∧ x ∉ tail :: p ∧ adm (p.length + 1) x ∧
    x ∈ rows a ∧ a ≠ c ∧ root ∈ rows a ∧ (∀ y ∈ tail :: p, y ∈ rows a → y = root) ∧
    (∀ a', x ∈ rows a' → a' ≠ c → a' ≠ a → ∀ y ∈ tail :: p, y ∉ rows a') ∧
    2 ≤ p.length + 1 ∧ S = (x :: tail :: p).toFinset

/-- The path `q (n-1), …, q 0`, most recent vertex first. -/
def pathTo (q : ℕ → Q) : ℕ → List Q
  | 0 => []
  | i + 1 => q i :: pathTo q i

/-- `lastCheck` after `i` steps along the polygon. -/
def lastOf (c : ℕ → ι) : ℕ → Option ι
  | 0 => none
  | i + 1 => some (c i)

theorem mem_pathTo {q : ℕ → Q} {n : ℕ} {y : Q} : y ∈ pathTo q n ↔ ∃ j, j < n ∧ y = q j := by
  induction n with
  | zero => simp [pathTo]
  | succ n ih =>
    simp only [pathTo, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨n, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j = n
      · left
        rw [h]
      · right
        exact ⟨j, by omega, rfl⟩

theorem length_pathTo (q : ℕ → Q) (n : ℕ) : (pathTo q n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pathTo, ih]

/-- The recursion follows a chordless polygon up to its last vertex but one. -/
theorem reach_polygon {rows : ι → Finset Q} {adm : ℕ → Q → Prop} {gmax k : ℕ} {q : ℕ → Q}
    {c : ℕ → ι} (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax)
    (hadm : ∀ i, 1 ≤ i → i < k → adm i (q i)) :
    ∀ i, i + 2 ≤ k → Reach rows adm gmax (q 0) (pathTo q (i + 1)) (lastOf c i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact Reach.start
  | succ i ih =>
    intro hi
    have h : Reach rows adm gmax (q 0) (q i :: pathTo q i) (lastOf c i) := ih (by omega)
    refine Reach.step (c i) (q (i + 1)) h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · cases i with
      | zero =>
        intro h0
        cases h0
      | succ i' =>
        intro heq
        have h1 : c i' = c (i' + 1) := Option.some.inj heq
        have h2 := hpoly.rows_inj i' (by omega) (i' + 1) (by omega) h1
        omega
    · exact hpoly.mem_left i (by omega)
    · have h1 := hpoly.mem_right i (by omega)
      rwa [Nat.mod_eq_of_lt (by omega)] at h1
    · intro heq
      have h1 := hpoly.inj (i + 1) (by omega) 0 (by omega) heq
      omega
    · intro hmem
      have hmem' : q (i + 1) ∈ pathTo q (i + 1) := hmem
      obtain ⟨j, hj, hqj⟩ := mem_pathTo.1 hmem'
      have h1 := hpoly.inj (i + 1) (by omega) j (by omega) hqj
      omega
    · rw [length_pathTo]
      exact hadm (i + 1) (by omega) (by omega)
    · intro a hqa hac y hy hya
      have hy' : y ∈ pathTo q (i + 1) := hy
      obtain ⟨j, hj, rfl⟩ := mem_pathTo.1 hy'
      have h1 := hpoly.step_rows (i := i + 1) (j := j) (by omega) (by omega) (by omega)
        (a := a) (by rw [Nat.add_sub_cancel]; exact hac) hqa hya
      omega
    · rw [length_pathTo]
      omega

/-- **C6-R12 (completeness of the recursion, for the model).**  Every chordless polygon with
`k ≤ gmax` qubits whose vertices pass the vertex filter is recorded by the search started at
its vertex `q 0`: its vertex set is `Emitted`. -/
theorem polygon_emitted {rows : ι → Finset Q} {adm : ℕ → Q → Prop} {gmax k : ℕ} {q : ℕ → Q}
    {c : ℕ → ι} (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax)
    (hadm : ∀ i, 1 ≤ i → i < k → adm i (q i)) :
    Emitted rows adm gmax (q 0) ((Finset.range k).image q) := by
  have h3 := hpoly.three
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
  have hreach : Reach rows adm gmax (q 0) (q (i + 1) :: pathTo q (i + 1)) (lastOf c (i + 1)) :=
    reach_polygon hpoly hk hadm (i + 1) (by omega)
  have hmemP : ∀ y, y ∈ q (i + 1) :: pathTo q (i + 1) → ∃ j, j < i + 2 ∧ y = q j := by
    intro y hy
    have hy' : y ∈ pathTo q (i + 2) := hy
    exact mem_pathTo.1 hy'
  refine ⟨pathTo q (i + 1), q (i + 1), lastOf c (i + 1), c (i + 1), q (i + 2), c (i + 2),
    hreach, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 : c i = c (i + 1) := Option.some.inj heq
    have h2 := hpoly.rows_inj i (by omega) (i + 1) (by omega) h1
    omega
  · exact hpoly.mem_left (i + 1) (by omega)
  · have h1 := hpoly.mem_right (i + 1) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at h1
  · intro heq
    have h1 := hpoly.inj (i + 2) (by omega) 0 (by omega) heq
    omega
  · intro hmem
    obtain ⟨j, hj, hqj⟩ := hmemP _ hmem
    have h1 := hpoly.inj (i + 2) (by omega) j (by omega) hqj
    omega
  · rw [length_pathTo]
    exact hadm (i + 2) (by omega) (by omega)
  · exact hpoly.mem_left (i + 2) (by omega)
  · intro heq
    have h1 := hpoly.rows_inj (i + 2) (by omega) (i + 1) (by omega) heq
    omega
  · have h1 := hpoly.mem_right (i + 2) (by omega)
    rwa [Nat.mod_self] at h1
  · intro y hy hya
    obtain ⟨j, hj, rfl⟩ := hmemP y hy
    rcases hpoly.only (c (i + 2)) (i + 2) (by omega) j (by omega) (by omega)
      (hpoly.mem_left (i + 2) (by omega)) hya with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [Nat.mod_self] at h2
      rw [h2]
    · have h4 := hpoly.rows_inj (i + 2) (by omega) j (by omega) h1
      omega
  · intro a' hqa hac hne y hy hya
    obtain ⟨j, hj, rfl⟩ := hmemP y hy
    have h1 := hpoly.step_rows (i := i + 2) (j := j) (by omega) (by omega) (by omega)
      (a := a') hac hqa hya
    exact hne h1.2.2
  · rw [length_pathTo]
    omega
  · ext z
    rw [Finset.mem_image, List.mem_toFinset]
    show (∃ j ∈ Finset.range (i + 3), q j = z) ↔ z ∈ pathTo q (i + 3)
    rw [mem_pathTo]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_range.1 hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_range.2 hj, rfl⟩

/-- Along a polygon, `q i` is joined to `q 0` in the qubit graph by a walk of `k - i` edges
(the return arc `q i, q (i+1), …, q (k-1), q 0`). -/
theorem IsPolygon.exists_return_walk {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) :
    ∀ d i, i + d = k → 1 ≤ d →
      ∃ w : (qubitGraph rows univ).Walk (q i) (q 0), w.length = d := by
  intro d
  induction d with
  | zero =>
    intro i _ hd
    omega
  | succ d ih =>
    intro i hi _
    have h3 := h.three
    have hadj : (qubitGraph rows univ).Adj (q i) (q ((i + 1) % k)) := by
      refine ⟨fun heq => ?_, Finset.mem_univ _, Finset.mem_univ _, c i,
        h.mem_left i (by omega), h.mem_right i (by omega)⟩
      have h1 := h.inj i (by omega) ((i + 1) % k) (Nat.mod_lt _ (by omega)) heq
      by_cases hlt : i + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at h1
        omega
      · have hik : i + 1 = k := by omega
        rw [hik, Nat.mod_self] at h1
        omega
    by_cases hd0 : d = 0
    · have hik : i + 1 = k := by omega
      rw [hik, Nat.mod_self] at hadj
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by rw [hd0]; rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at hadj
      obtain ⟨w, hw⟩ := ih (i + 1) (by omega) (by omega)
      exact ⟨SimpleGraph.Walk.cons hadj w, by rw [SimpleGraph.Walk.length_cons, hw]⟩

/-- **C6-R12 / C10-R11(i) (completeness of the recursion with the vertex filter of the
program).**  Let `fib` be the fibre index and `dist` a table that is a lower bound for the
distance to the root in the qubit graph as far as distances `≤ gmax` are concerned (the
breadth-first distance of `cycles.cpp:123-124`; the table truncated at `gmax` of
`search.cpp:319-323`, where farther vertices carry 255).  A chordless polygon with
`k ≤ gmax` qubits, numbered from a vertex `q 0` of least fibre, is recorded by the search
started at `q 0`: neither the fibre test (`cycles.cpp:93`) nor the return-arc test
(`cycles.cpp:95`) rejects it. -/
theorem polygon_emitted_of_fibre {rows : ι → Finset Q} {gmax k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax) (fib dist : Q → ℕ)
    (hfib : ∀ i, i < k → fib (q 0) ≤ fib (q i))
    (hdist : ∀ x (w : (qubitGraph rows univ).Walk x (q 0)), w.length ≤ gmax →
      dist x ≤ w.length) :
    Emitted rows (fun size x => fib (q 0) ≤ fib x ∧ size + 1 + (dist x - 1) ≤ gmax) gmax (q 0)
      ((Finset.range k).image q) := by
  refine polygon_emitted hpoly hk fun i hi1 hik => ⟨hfib i hik, ?_⟩
  obtain ⟨w, hw⟩ := hpoly.exists_return_walk (k - i) i (by omega) (by omega)
  have h1 := hdist (q i) w (by omega)
  omega

/-! ### Bridge: a chordless cycle of the Tanner graph is a polygon in the sense of `IsPolygon` -/

/-- The edges of a walk are the pairs of consecutive vertices. -/
theorem exists_getVert_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ m, m < p.length ∧ e = s(p.getVert m, p.getVert (m + 1)) := by
  induction p with
  | nil => simp at he
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.edges_cons] at he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨0, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ,
        SimpleGraph.Walk.getVert_zero]
    · obtain ⟨m, hm, rfl⟩ := ih he
      refine ⟨m + 1, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]

/-- Along a walk of the Tanner graph that starts at a qubit, the vertices at even positions
are qubits and those at odd positions are rows. -/
theorem getVert_side {rows : ι → Finset Q} {L : Finset Q} {r : Q} {y : Q ⊕ ι}
    (c : (tanner rows L).Walk (Sum.inl r) y) :
    ∀ j, j ≤ c.length → (j % 2 = 0 → ∃ x, c.getVert j = Sum.inl x) ∧
      (j % 2 = 1 → ∃ i, c.getVert j = Sum.inr i) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨fun _ => ⟨r, c.getVert_zero⟩, fun h => by omega⟩
  | succ j ih =>
    intro hj
    have hadj := c.adj_getVert_succ (by omega : j < c.length)
    obtain ⟨h0, h1⟩ := ih (by omega)
    constructor
    · intro hpar
      obtain ⟨i, hi⟩ := h1 (by omega)
      rw [hi] at hadj
      rcases hv : c.getVert (j + 1) with x | i'
      · exact ⟨x, rfl⟩
      · rw [hv] at hadj
        exact absurd hadj tanner_adj_inr_inr
    · intro hpar
      obtain ⟨x, hx⟩ := h0 (by omega)
      rw [hx] at hadj
      rcases hv : c.getVert (j + 1) with x' | i'
      · rw [hv] at hadj
        exact absurd hadj tanner_adj_inl_inl
      · exact ⟨i', rfl⟩

/-- **Bridge between the two descriptions of a polygon.**  Under H3, a chordless cycle of the
restricted Tanner graph through the qubit `r` is a polygon in the explicit sense of
`IsPolygon`, numbered from `q 0 = r`; its size is half the length of the cycle and its
vertex set is `qubitsOf`. -/
theorem exists_isPolygon_of_chordless_cycle {rows : ι → Finset Q} {L : Finset Q}
    (hsq : SquareFree rows) {r : Q} {c : (tanner rows L).Walk (Sum.inl r) (Sum.inl r)}
    (hc : c.IsCycle) (hch : Chordless rows c) :
    ∃ (k : ℕ) (q : ℕ → Q) (cc : ℕ → ι), IsPolygon rows k q cc ∧ q 0 = r ∧
      2 * k = c.length ∧ (Finset.range k).image q = qubitsOf c := by
  have h6 := six_le_length_of_isCycle hsq hc
  have hcard := two_mul_card_qubitsOf hc
  obtain ⟨k, hk⟩ : ∃ k, k = (qubitsOf c).card := ⟨_, rfl⟩
  have hn : c.length = 2 * k := by rw [hk]; exact hcard.symm
  have hside := getVert_side c
  have hinj : ∀ a b, a ≤ c.length - 1 → b ≤ c.length - 1 → c.getVert a = c.getVert b →
      a = b := fun a b ha hb h =>
    hc.getVert_injOn' (show a ∈ {i | i ≤ c.length - 1} from ha)
      (show b ∈ {i | i ≤ c.length - 1} from hb) h
  have hend : c.getVert c.length = Sum.inl r := c.getVert_length
  have h0 : c.getVert 0 = Sum.inl r := c.getVert_zero
  obtain ⟨i0, -⟩ := (hside 1 (by omega)).2 (by omega)
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ → Q,
      q = fun i => Sum.elim id (fun _ => r) (c.getVert (2 * i)) := ⟨_, rfl⟩
  obtain ⟨cc, hccdef⟩ : ∃ cc : ℕ → ι,
      cc = fun i => Sum.elim (fun _ => i0) id (c.getVert (2 * i + 1)) := ⟨_, rfl⟩
  have hq : ∀ i, 2 * i ≤ c.length → c.getVert (2 * i) = Sum.inl (q i) := by
    intro i hi
    obtain ⟨x, hx⟩ := (hside (2 * i) hi).1 (by omega)
    have h1 : q i = x := by
      rw [hqdef]
      show Sum.elim id (fun _ => r) (c.getVert (2 * i)) = x
      rw [hx]
      rfl
    rw [h1, hx]
  have hcc : ∀ i, 2 * i + 1 ≤ c.length → c.getVert (2 * i + 1) = Sum.inr (cc i) := by
    intro i hi
    obtain ⟨x, hx⟩ := (hside (2 * i + 1) hi).2 (by omega)
    have h1 : cc i = x := by
      rw [hccdef]
      show Sum.elim (fun _ => i0) id (c.getVert (2 * i + 1)) = x
      rw [hx]
      rfl
    rw [h1, hx]
  have hq0 : q 0 = r := by
    have h1 := hq 0 (by omega)
    rw [h0] at h1
    exact (Sum.inl.inj h1).symm
  have hinjq : ∀ i, i < k → ∀ j, j < k → q i = q j → i = j := by
    intro i hi j hj h
    have h1 := hinj (2 * i) (2 * j) (by omega) (by omega)
      (by rw [hq i (by omega), hq j (by omega), h])
    omega
  have hinjc : ∀ i, i < k → ∀ j, j < k → cc i = cc j → i = j := by
    intro i hi j hj h
    have h1 := hinj (2 * i + 1) (2 * j + 1) (by omega) (by omega)
      (by rw [hcc i (by omega), hcc j (by omega), h])
    omega
  -- a polygon edge at `q i` leads to `cc i` or to the previous row
  have hH : ∀ i, i < k → ∀ r', s(Sum.inl (q i), Sum.inr r') ∈ c.edges →
      r' = cc i ∨ (i = 0 ∧ r' = cc (k - 1)) ∨ (i ≠ 0 ∧ r' = cc (i - 1)) := by
    intro i hi r' he
    obtain ⟨m, hm, hme⟩ := exists_getVert_of_mem_edges c he
    rcases Sym2.eq_iff.1 hme with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hmi : m = 2 * i := hinj m (2 * i) (by omega) (by omega)
        (by rw [← h1, hq i (by omega)])
      rw [hmi, hcc i (by omega)] at h2
      exact Sum.inr.inj h2
    · right
      by_cases hmn : m + 1 = c.length
      · left
        have h3 : c.getVert (2 * i) = c.getVert 0 := by
          rw [hq i (by omega), h1, hmn, hend, h0]
        have h4 := hinj (2 * i) 0 (by omega) (by omega) h3
        have hm' : m = 2 * (k - 1) + 1 := by omega
        rw [hm', hcc (k - 1) (by omega)] at h2
        exact ⟨by omega, Sum.inr.inj h2⟩
      · right
        have hmi : m + 1 = 2 * i := hinj (m + 1) (2 * i) (by omega) (by omega)
          (by rw [← h1, hq i (by omega)])
        have hm' : m = 2 * (i - 1) + 1 := by omega
        rw [hm', hcc (i - 1) (by omega)] at h2
        exact ⟨by omega, Sum.inr.inj h2⟩
  have hmemL : ∀ i, i < k → q i ∈ rows (cc i) := by
    intro i hi
    have h1 := c.adj_getVert_succ (by omega : 2 * i < c.length)
    rw [hq i (by omega), hcc i (by omega)] at h1
    exact h1.2
  refine ⟨k, q, cc, ⟨by omega, hinjq, hinjc, hmemL, ?_, ?_⟩, hq0, hn.symm, ?_⟩
  · -- mem_right
    intro i hi
    have h1 := c.adj_getVert_succ (by omega : 2 * i + 1 < c.length)
    rw [hcc i (by omega)] at h1
    by_cases hlt : i + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
      have h2 : 2 * i + 1 + 1 = 2 * (i + 1) := by omega
      rw [h2, hq (i + 1) (by omega)] at h1
      exact h1.2
    · have hik : i + 1 = k := by omega
      rw [hik, Nat.mod_self, hq0]
      have h2 : 2 * i + 1 + 1 = c.length := by omega
      rw [h2, hend] at h1
      exact h1.2
  · -- only
    intro r' i hi j hj hij hqi hqj
    have hne : q i ≠ q j := fun h => hij (hinjq i hi j hj h)
    have hsi : Sum.inl (q i) ∈ c.support := by
      rw [← hq i (by omega)]
      exact c.getVert_mem_support _
    have hsj : Sum.inl (q j) ∈ c.support := by
      rw [← hq j (by omega)]
      exact c.getVert_mem_support _
    obtain ⟨e1, e2⟩ := hch r' (q i) (q j) hne hsi hsj hqi hqj
    have e2' : s(Sum.inl (q j), Sum.inr r') ∈ c.edges := by
      rw [Sym2.eq_swap]
      exact e2
    rcases hH i hi r' e1 with h1 | ⟨hi0, h1⟩ | ⟨hi0, h1⟩ <;>
      rcases hH j hj r' e2' with h2 | ⟨hj0, h2⟩ | ⟨hj0, h2⟩
    · exact absurd (hinjc i hi j hj (h1.symm.trans h2)) hij
    · have h3 := hinjc i hi (k - 1) (by omega) (h1.symm.trans h2)
      refine Or.inl ⟨h1, ?_⟩
      rw [show i + 1 = k from by omega, Nat.mod_self]
      exact hj0
    · have h3 := hinjc i hi (j - 1) (by omega) (h1.symm.trans h2)
      refine Or.inl ⟨h1, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have h3 := hinjc (k - 1) (by omega) j hj (h1.symm.trans h2)
      refine Or.inr ⟨h2, ?_⟩
      rw [show j + 1 = k from by omega, Nat.mod_self]
      exact hi0
    · omega
    · have h3 := hinjc (k - 1) (by omega) (j - 1) (by omega) (h1.symm.trans h2)
      omega
    · have h3 := hinjc (i - 1) (by omega) j hj (h1.symm.trans h2)
      refine Or.inr ⟨h2, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have h3 := hinjc (i - 1) (by omega) (k - 1) (by omega) (h1.symm.trans h2)
      omega
    · have h3 := hinjc (i - 1) (by omega) (j - 1) (by omega) (h1.symm.trans h2)
      omega
  · -- the vertex set
    ext z
    rw [Finset.mem_image, mem_qubitsOf, SimpleGraph.Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨2 * i, hq i (by have := Finset.mem_range.1 hi; omega),
        by have := Finset.mem_range.1 hi; omega⟩
    · rintro ⟨m, hm, hmle⟩
      rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
      · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
        by_cases hik : i < k
        · refine ⟨i, Finset.mem_range.2 hik, ?_⟩
          rw [hq i hmle] at hm
          exact Sum.inl.inj hm
        · have h1 : 2 * i = c.length := by omega
          rw [h1, hend] at hm
          exact ⟨0, Finset.mem_range.2 (by omega), by rw [hq0]; exact Sum.inl.inj hm⟩
      · obtain ⟨i, hi⟩ := (hside m hmle).2 hpar
        rw [hi] at hm
        cases hm

/-- **C6-R12 (root enumeration modulo the shift, for the model of `polygons`/`makeSeeds`).**
This discharges the hypothesis `hRoots` of `exists_lexMin_rooted` when the set of roots is
produced by the model `Emitted` of the recursion.

Hypotheses and their origin in `cycles.cpp`:
* `G` is closed under composition and every element permutes the rows (the powers of the
  shift, H4);
* `fib` is the fibre index, invariant under `G`; `IsRoot` marks the start vertices
  (`q % m == 0`, line 122); `hanchor`: every qubit can be moved to a start vertex
  (`exists_shift_iterate_anchor`);
* `dist r` is at most the distance to `r` in the qubit graph, for distances `≤ gmax` (the
  breadth-first table of lines 123-124; exactness of the BFS is a statement about code);
* `canon` returns a translate of its argument (`canonical`, lines 78-88; statement about
  code);
* `hRootsDef`: every set emitted from a start vertex is stored in canonical form
  (line 105).

Conclusion: for every chordless polygon of the full Tanner graph with at most `gmax` qubits,
some element of `G` maps its qubit set to a stored root. -/
theorem roots_complete_of_model {rows : ι → Finset Q} (hsq : SquareFree rows)
    (G : Set (Equiv.Perm Q)) (hGmul : ∀ σ ∈ G, ∀ τ ∈ G, σ.trans τ ∈ G)
    (hperm : ∀ σ ∈ G, PermutesRows rows σ) (fib : Q → ℕ)
    (hfib : ∀ σ ∈ G, ∀ x, fib (σ x) = fib x) (IsRoot : Q → Prop)
    (hanchor : ∀ a, ∃ σ ∈ G, IsRoot (σ a)) (dist : Q → Q → ℕ) (gmax : ℕ)
    (hdist : ∀ r x (w : (qubitGraph rows univ).Walk x r), w.length ≤ gmax →
      dist r x ≤ w.length)
    (canon : Finset Q → Finset Q) (hcanon : ∀ S, ∃ σ ∈ G, canon S = S.map σ.toEmbedding)
    (Roots : Set (Finset Q))
    (hRootsDef : ∀ r S, IsRoot r →
      Emitted rows (fun size x => fib r ≤ fib x ∧ size + 1 + (dist r x - 1) ≤ gmax) gmax r S →
        canon S ∈ Roots) :
    ∀ (x : Q ⊕ ι) (c : (tanner rows univ).Walk x x), c.IsCycle → Chordless rows c →
      c.length ≤ 2 * gmax → ∃ σ ∈ G, (qubitsOf c).map σ.toEmbedding ∈ Roots := by
  classical
  intro x c hc hch hlen
  have h3 := hc.three_le_length
  have hcard := two_mul_card_qubitsOf hc
  have hne : (qubitsOf c).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (qubitsOf c) fib hne
  obtain ⟨σ1, hσ1, hroot⟩ := hanchor a
  obtain ⟨y, c1, hc1, hlen1, hqu1, hch1⟩ := exists_cycle_of_permutesRows (hperm σ1 hσ1)
    (L := univ) (L' := univ) (fun _ _ => Finset.mem_univ _) hc
  have hch1' := hch1 hch
  have hr : Sum.inl (σ1 a) ∈ c1.support := by
    rw [← mem_qubitsOf, hqu1]
    exact Finset.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨c2, hc2def⟩ : ∃ c2 : (tanner rows univ).Walk (Sum.inl (σ1 a)) (Sum.inl (σ1 a)),
      c2 = c1.rotate (Sum.inl (σ1 a)) hr := ⟨_, rfl⟩
  have hc2 : c2.IsCycle := by rw [hc2def]; exact hc1.rotate hr
  have hsup : ∀ z, z ∈ c2.support ↔ z ∈ c1.support := by
    intro z
    rw [hc2def]
    exact c1.mem_support_rotate_iff (Sum.inl (σ1 a)) hr
  have hedg : ∀ e, e ∈ c2.edges ↔ e ∈ c1.edges := by
    intro e
    rw [hc2def]
    exact (c1.rotate_edges (Sum.inl (σ1 a)) hr).mem_iff
  have hch2 : Chordless rows c2 := by
    intro e q q' hneq hq hq' hqe hq'e
    rw [hsup] at hq hq'
    rw [hedg, hedg]
    exact hch1' e q q' hneq hq hq' hqe hq'e
  have hlen2 : c2.length = c1.length := by rw [hc2def]; exact c1.length_rotate _ _
  have hqu2 : qubitsOf c2 = qubitsOf c1 := by
    ext z
    rw [mem_qubitsOf, mem_qubitsOf, hsup]
  obtain ⟨k, q, cc, hpoly, hq0, hk2, himg⟩ := exists_isPolygon_of_chordless_cycle hsq hc2 hch2
  have hk : k ≤ gmax := by omega
  have hfib' : ∀ i, i < k → fib (q 0) ≤ fib (q i) := by
    intro i hi
    have h1 : q i ∈ (Finset.range k).image q :=
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
    rw [himg, hqu2, hqu1] at h1
    obtain ⟨b, hb, hbq⟩ := Finset.mem_map.1 h1
    have h2 : fib (q i) = fib b := by rw [← hbq]; exact hfib σ1 hσ1 b
    rw [hq0, hfib σ1 hσ1 a, h2]
    exact hamin b hb
  have hem := polygon_emitted_of_fibre hpoly hk fib (dist (q 0)) hfib' (hdist (q 0))
  have hrootq : IsRoot (q 0) := by rw [hq0]; exact hroot
  have hcan := hRootsDef (q 0) _ hrootq hem
  obtain ⟨σ2, hσ2, hσ2eq⟩ := hcanon ((Finset.range k).image q)
  refine ⟨σ1.trans σ2, hGmul σ1 hσ1 σ2 hσ2, ?_⟩
  have h4 : (qubitsOf c).map (σ1.trans σ2).toEmbedding
      = ((Finset.range k).image q).map σ2.toEmbedding := by
    rw [himg, hqu2, hqu1]
    ext z
    simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]
  rw [h4, ← hσ2eq]
  exact hcan

end QEDVerify.Code06

/-! ### Axiom audit: every theorem of this file (only `propext`, `Classical.choice`,
`Quot.sound` may appear; `sorryAx` would mean an unfinished proof) -/

#print axioms QEDVerify.Code06.supp_indicator
#print axioms QEDVerify.Code06.indicator_ne_zero
#print axioms QEDVerify.Code06.sum_indicator
#print axioms QEDVerify.Code06.parityOn_eq_card
#print axioms QEDVerify.Code06.mem_kerOf_iff
#print axioms QEDVerify.Code06.parityOn_indicator_comm
#print axioms QEDVerify.Code06.isCheck_zero
#print axioms QEDVerify.Code06.isCheck_sum
#print axioms QEDVerify.Code06.isCheck_mono
#print axioms QEDVerify.Code06.isCheck_ones_of_odd_cover
#print axioms QEDVerify.Code06.isCheck_ones_of_partition
#print axioms QEDVerify.Code06.even_wt_of_odd_degree
#print axioms QEDVerify.Code06.monotone_majority
#print axioms QEDVerify.Code06.eq_zero_of_forbidden
#print axioms QEDVerify.Code06.card_odd_checks_le
#print axioms QEDVerify.Code06.card_add_card_odd_class_le
#print axioms QEDVerify.Code06.permute_indicator
#print axioms QEDVerify.Code06.parityOn_map_permute
#print axioms QEDVerify.Code06.map_symm_map
#print axioms QEDVerify.Code06.permute_mem_kerOf_iff
#print axioms QEDVerify.Code06.permute_mem_rowSpace
#print axioms QEDVerify.Code06.permute_mem_rowSpace_iff
#print axioms QEDVerify.Code06.isAut_of_mapsRows
#print axioms QEDVerify.Code06.excluded_of_row_exchange
#print axioms QEDVerify.Code06.shift_lt_iff
#print axioms QEDVerify.Code06.tanner_adj_inl_inr
#print axioms QEDVerify.Code06.tanner_adj_inr_inl
#print axioms QEDVerify.Code06.tanner_adj_inl_inl
#print axioms QEDVerify.Code06.tanner_adj_inr_inr
#print axioms QEDVerify.Code06.tanner_mono
#print axioms QEDVerify.Code06.mem_of_tanner_adj_inl
#print axioms QEDVerify.Code06.exists_mem_of_tanner_adj_inr
#print axioms QEDVerify.Code06.two_mul_countP_isLeft_support
#print axioms QEDVerify.Code06.mem_qubitsOf
#print axioms QEDVerify.Code06.length_filterMap_getLeft
#print axioms QEDVerify.Code06.two_mul_card_qubitsOf
#print axioms QEDVerify.Code06.eq_or_exists_adj_of_mem_support
#print axioms QEDVerify.Code06.mem_of_inl_mem_support_cycle
#print axioms QEDVerify.Code06.HasPolygon.mono
#print axioms QEDVerify.Code06.lt_length_of_not_hasPolygon
#print axioms QEDVerify.Code06.tanner_no_square
#print axioms QEDVerify.Code06.six_le_length_of_isCycle
#print axioms QEDVerify.Code06.exists_involution_of_even
#print axioms QEDVerify.Code06.exists_isPairing
#print axioms QEDVerify.Code06.pairGraph_degree
#print axioms QEDVerify.Code06.pairGraph_isRegularOfDegree
#print axioms QEDVerify.Code06.exists_tanner_lift
#print axioms QEDVerify.Code06.exists_tanner_cycle_of_pairGraph_cycle
#print axioms QEDVerify.Code06.hasPolygon_of_card_lt_odd
#print axioms QEDVerify.Code06.hasPolygon_of_card_lt_even
#print axioms QEDVerify.Code06.hasPolygon_cubic_odd
#print axioms QEDVerify.Code06.hasPolygon_cubic_even
#print axioms QEDVerify.Code06.hasPolygon_quartic_odd
#print axioms QEDVerify.Code06.hasPolygon_quartic_even
#print axioms QEDVerify.Code06.mooreCubic_values
#print axioms QEDVerify.Code06.hasPolygon_of_card_lt_mooreCubic
#print axioms QEDVerify.Code06.hasPolygon_table
#print axioms QEDVerify.Code06.code6_cutoff40
#print axioms QEDVerify.Code06.code10_cutoff30
#print axioms QEDVerify.Code06.four_le_card_of_closed
#print axioms QEDVerify.Code06.edges_mem_of_shortest_cycle
#print axioms QEDVerify.Code06.chordless_of_shortest
#print axioms QEDVerify.Code06.Chordless.card_inter_le_two
#print axioms QEDVerify.Code06.mem_of_qubitGraph_walk
#print axioms QEDVerify.Code06.exists_tanner_walk_of_qubitGraph_walk
#print axioms QEDVerify.Code06.hasPolygon_of_new_qubit
#print axioms QEDVerify.Code06.not_mem_of_makesShortCycle
#print axioms QEDVerify.Code06.level_succ_card_local
#print axioms QEDVerify.Code06.exists_adj_level_succ
#print axioms QEDVerify.Code06.tanner_degree_inl
#print axioms QEDVerify.Code06.tanner_degree_inr
#print axioms QEDVerify.Code06.third_hit_core
#print axioms QEDVerify.Code06.card_ge_28_of_four_hits
#print axioms QEDVerify.Code06.card_ge_39_of_four_hits
#print axioms QEDVerify.Code06.card_ge_60_of_four_hits
#print axioms QEDVerify.Code06.card_inter_row_le_two
#print axioms QEDVerify.Code06.not_mem_of_third_hit
#print axioms QEDVerify.Code06.rowSum_zero
#print axioms QEDVerify.Code06.rowSum_cons
#print axioms QEDVerify.Code06.rowSum_add
#print axioms QEDVerify.Code06.rowSum_finset_sum
#print axioms QEDVerify.Code06.isCheck_rowSum
#print axioms QEDVerify.Code06.exists_mem_of_rowSum_ne_zero
#print axioms QEDVerify.Code06.Clean.single
#print axioms QEDVerify.Code06.Clean.rowSum_apply
#print axioms QEDVerify.Code06.Clean.sum_on
#print axioms QEDVerify.Code06.Clean.cut
#print axioms QEDVerify.Code06.Packed.zero
#print axioms QEDVerify.Code06.Packed.mono
#print axioms QEDVerify.Code06.Packed.card_le
#print axioms QEDVerify.Code06.Packed.add
#print axioms QEDVerify.Code06.Packed.add_row
#print axioms QEDVerify.Code06.Packed.add_clean
#print axioms QEDVerify.Code06.Packed.child_budget
#print axioms QEDVerify.Code06.child_budget_rows
#print axioms QEDVerify.Code06.permutesRows_symm
#print axioms QEDVerify.Code06.rows_injective_of_squareFree
#print axioms QEDVerify.Code06.permutesRows_of_mapsRows
#print axioms QEDVerify.Code06.exists_cycle_of_permutesRows
#print axioms QEDVerify.Code06.hasPolygon_map_iff
#print axioms QEDVerify.Code06.exists_shortest_cycle
#print axioms QEDVerify.Code06.Chordless.mapLe
#print axioms QEDVerify.Code06.exists_least_name
#print axioms QEDVerify.Code06.exists_lexMin_rooted
#print axioms QEDVerify.Code06.exists_lexMin_rooted_cubic
#print axioms QEDVerify.Code06.exists_qubitGraph_walk_of_tanner_walk
#print axioms QEDVerify.Code06.return_arc
#print axioms QEDVerify.Code06.squareFree_of_union_card
#print axioms QEDVerify.Code06.lowest_coord_mem_pivots
#print axioms QEDVerify.Code06.rowspace_test
#print axioms QEDVerify.Code06.hasPolygon_iff_card_qubitsOf
#print axioms QEDVerify.Code06.qubitsOf_subset_of_isCycle
#print axioms QEDVerify.Code06.hasPolygon_card
#print axioms QEDVerify.Code06.exists_cycle_of_nonbacktracking
#print axioms QEDVerify.Code06.exists_cycle_of_locally_injective
#print axioms QEDVerify.Code06.shift_iterate
#print axioms QEDVerify.Code06.exists_shift_iterate_anchor
#print axioms QEDVerify.Code06.IsPolygon.step_rows
#print axioms QEDVerify.Code06.mem_pathTo
#print axioms QEDVerify.Code06.length_pathTo
#print axioms QEDVerify.Code06.reach_polygon
#print axioms QEDVerify.Code06.polygon_emitted
#print axioms QEDVerify.Code06.IsPolygon.exists_return_walk
#print axioms QEDVerify.Code06.polygon_emitted_of_fibre
#print axioms QEDVerify.Code06.exists_getVert_of_mem_edges
#print axioms QEDVerify.Code06.getVert_side
#print axioms QEDVerify.Code06.exists_isPolygon_of_chordless_cycle
#print axioms QEDVerify.Code06.roots_complete_of_model
