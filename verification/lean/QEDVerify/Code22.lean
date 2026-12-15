/-
New pruning rules of the code22 search (`memory/entries/0026_code22/tools/search.cpp`,
`moore.hpp`, `prep_cert.py`; rule catalogue `verification/rules/BY_CODE.md`, rule IDs `C22-R1 … C22-R23`).

Everything in this file is proved (no `sorry`, no axioms beyond Lean's three standard ones; see
the `#print axioms` block at the end).  Rules that are theorems of the shared library or of
`QEDVerify.Code06` are not repeated. See `verification/rules/RULES.md` for the corresponding
theorems.

Setting as in `QEDVerify.Code06`.  `H` is the first block of qubits (`q < n/2`), `p : Q → ℕ`
the fibre priority `priorityQ`, `𝓛*` the logicals of least `(|v|, |v ∩ H|)`, i.e.
`C.IsCostMin (lexCost (blockWt H))`, and `𝓛**` the logicals of least
`(|v|, |v ∩ H|, k(v), π(v))`, i.e. `C.IsCostMin (cost4 rows H p)`.

Contents.
* C22-R5   the four-level normal form: `polyGirth`, `prio`, `cost4`, `isCostMin_lex_iff`,
           `IsCostMin4.proj`, `cost4_permute`, `exists_isCostMin4_normalized`,
           `exists_isCostMin4_rooted` (the root composed with the four-level minimum);
* C22-R13, C22-R17  `partial_improvement`, `partial_improvement_le`;
* C22-R14  `prio_le_of_cyclic_replacement`;
* C22-R15  `mirror`, `mirror_extension`, `mirror_legal`;
* C22-R16  `pair_rule`;
* C22-R18  priced spoke trees: `BTree`, `IsSpokeTree`, `exists_spoke_tree`,
           `priced_spoke_trees`, `priced_spoke_trees_cut`.
-/
import QEDVerify
import QEDVerify.Code06

set_option linter.unusedSectionVars false

namespace QEDVerify.Code22

open Finset Code06

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {ι : Type*}

/-! ### C22-R5: the four-level normal form -/

/-- A logical is a minimum for the lexicographic cost `(c₁, c₂)` iff it is a minimum for `c₁`
and has the least `c₂` among the minima for `c₁`. -/
theorem isCostMin_lex_iff {C : Sector Q} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (c₁ : (Q → ZMod 2) → α) (c₂ : (Q → ZMod 2) → β) (v : Q → ZMod 2) :
    C.IsCostMin (fun x => toLex (c₁ x, c₂ x)) v ↔
      C.IsCostMin c₁ v ∧ ∀ w, C.IsCostMin c₁ w → c₂ v ≤ c₂ w := by
  constructor
  · intro hv
    have h1 : C.IsCostMin c₁ v := by
      refine ⟨hv.1, fun w hw => ?_⟩
      have h : toLex (c₁ v, c₂ v) ≤ toLex (c₁ w, c₂ w) := hv.2 w hw
      rcases Prod.Lex.toLex_le_toLex.1 h with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    refine ⟨h1, fun w hw => ?_⟩
    have h : toLex (c₁ v, c₂ v) ≤ toLex (c₁ w, c₂ w) := hv.2 w hw.1
    rcases Prod.Lex.toLex_le_toLex.1 h with h | ⟨_, h⟩
    · exact absurd (hw.2 v hv.1) (not_le.2 h)
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, fun w hw => ?_⟩
    show toLex (c₁ v, c₂ v) ≤ toLex (c₁ w, c₂ w)
    rw [Prod.Lex.toLex_le_toLex]
    rcases (h1.2 w hw).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, h2 w ⟨hw, fun x hx => ?_⟩⟩
      have h3 : c₁ w = c₁ v := h.symm
      rw [h3]
      exact h1.2 x hx

/-- `k(L)`: the least size of a polygon inside `L` (`0` if there is none; every statement below
uses `k` only through comparisons that are insensitive to this convention). -/
noncomputable def polyGirth (rows : ι → Finset Q) (L : Finset Q) : ℕ :=
  sInf {k | HasPolygon rows L k}

theorem polyGirth_le {rows : ι → Finset Q} {L : Finset Q} {k : ℕ} (h : HasPolygon rows L k) :
    polyGirth rows L ≤ k :=
  Nat.sInf_le h

theorem hasPolygon_polyGirth {rows : ι → Finset Q} {L : Finset Q} {k : ℕ}
    (h : HasPolygon rows L k) : HasPolygon rows L (polyGirth rows L) :=
  Nat.sInf_mem (s := {k | HasPolygon rows L k}) ⟨k, h⟩

/-- A polygon inside `L` has at most `|L|` qubits. -/
theorem hasPolygon_card_of_hasPolygon {rows : ι → Finset Q} {L : Finset Q} {k : ℕ}
    (h : HasPolygon rows L k) : HasPolygon rows L L.card := by
  obtain ⟨x, c, hc, -⟩ := h
  have h2 := two_mul_card_qubitsOf hc
  have h3 := Finset.card_le_card (qubitsOf_subset_of_isCycle hc)
  exact ⟨x, c, hc, by omega⟩

theorem polyGirth_map {rows : ι → Finset Q} {σ : Equiv.Perm Q} (hσ : PermutesRows rows σ)
    (L : Finset Q) : polyGirth rows (L.map σ.toEmbedding) = polyGirth rows L := by
  unfold polyGirth
  congr 1
  ext k
  exact hasPolygon_map_iff hσ L k

/-- The additive priority `π(v) = Σ_{q ∈ v} π(q)` (`priorityQ`, `search.cpp:174-177`). -/
def prio (p : Q → ℕ) (v : Q → ZMod 2) : ℕ := ∑ q ∈ supp v, p q

/-- The cost `(|v|, |v ∩ H|, k(v))`. -/
noncomputable def cost3 (rows : ι → Finset Q) (H : Finset Q) (v : Q → ZMod 2) :
    (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (Sector.lexCost (Sector.blockWt H) v, polyGirth rows (supp v))

/-- The four-level cost `(|v|, |v ∩ H|, k(v), π(v))` of C22-R5, ordered lexicographically.
(The nesting is to the left, so that the first two coordinates are literally the shared
`lexCost (blockWt H)`; as an order on quadruples it is the lexicographic order.) -/
noncomputable def cost4 (rows : ι → Finset Q) (H : Finset Q) (p : Q → ℕ) (v : Q → ZMod 2) :
    ((ℕ ×ₗ ℕ) ×ₗ ℕ) ×ₗ ℕ :=
  toLex (cost3 rows H v, prio p v)

/-- **C22-R5 (c).**  A member `v` of `𝓛**` is a member of `𝓛*`; its `k` is least among the
members of `𝓛*`; and its priority is least among the members of `𝓛*` with the same `k`. -/
theorem IsCostMin4.proj {C : Sector Q} {rows : ι → Finset Q} {H : Finset Q} {p : Q → ℕ}
    {v : Q → ZMod 2} (hv : C.IsCostMin (cost4 rows H p) v) :
    C.IsCostMin (Sector.lexCost (Sector.blockWt H)) v ∧
    (∀ w, C.IsCostMin (Sector.lexCost (Sector.blockWt H)) w →
      polyGirth rows (supp v) ≤ polyGirth rows (supp w)) ∧
    (∀ w, C.IsCostMin (Sector.lexCost (Sector.blockWt H)) w →
      polyGirth rows (supp w) = polyGirth rows (supp v) → prio p v ≤ prio p w) := by
  have h4 : C.IsCostMin (fun x => toLex (cost3 rows H x, prio p x)) v := hv
  obtain ⟨h3, hprio⟩ := (isCostMin_lex_iff (cost3 rows H) (prio p) v).1 h4
  have h3' : C.IsCostMin (fun x => toLex (Sector.lexCost (Sector.blockWt H) x,
      polyGirth rows (supp x))) v := h3
  obtain ⟨h2, hk⟩ := (isCostMin_lex_iff (Sector.lexCost (Sector.blockWt H))
    (fun x => polyGirth rows (supp x)) v).1 h3'
  refine ⟨h2, hk, fun w hw hkw => hprio w ?_⟩
  have h5 : C.IsCostMin (fun x => toLex (Sector.lexCost (Sector.blockWt H) x,
      polyGirth rows (supp x))) w :=
    (isCostMin_lex_iff (Sector.lexCost (Sector.blockWt H))
      (fun x => polyGirth rows (supp x)) w).2 ⟨hw, fun w' hw' => by
        show polyGirth rows (supp w) ≤ polyGirth rows (supp w')
        rw [hkw]
        exact hk w' hw'⟩
  exact h5

/-- **C22-R5 (b).**  A symmetry that permutes the rows, maps `H` to itself and preserves the
priority of every qubit (a translation inside the fibres) preserves the four-level cost. -/
theorem cost4_permute {rows : ι → Finset Q} {H : Finset Q} {p : Q → ℕ} {σ : Equiv.Perm Q}
    (hperm : PermutesRows rows σ) (hH : ∀ q, σ q ∈ H ↔ q ∈ H) (hp : ∀ q, p (σ q) = p q)
    (v : Q → ZMod 2) : cost4 rows H p (permute σ v) = cost4 rows H p v := by
  have h1 : prio p (permute σ v) = prio p v := by
    unfold prio
    rw [supp_permute, Finset.sum_map]
    exact Finset.sum_congr rfl fun q _ => hp q
  have h2 : polyGirth rows (supp (permute σ v)) = polyGirth rows (supp v) := by
    rw [supp_permute, polyGirth_map hperm]
  unfold cost4 cost3 Sector.lexCost
  rw [h1, h2, wt_permute, blockWt_permute hH]

/-- **C22-R5 (a), (b), composed with a normal form** (instance of the shared
`exists_isCostMin_normalized`).  If a logical exists and every logical can be moved into the
normal form `Good` by a symmetry of the set `G` (translations: they permute the rows, preserve
`H` and the priorities), there is a member of `𝓛**` in normal form. -/
theorem exists_isCostMin4_normalized {C : Sector Q} {rows : ι → Finset Q} {H : Finset Q}
    {p : Q → ℕ} (G : Set (Equiv.Perm Q)) (hG : ∀ σ ∈ G, C.IsAut σ)
    (hperm : ∀ σ ∈ G, PermutesRows rows σ) (hH : ∀ σ ∈ G, ∀ q, σ q ∈ H ↔ q ∈ H)
    (hp : ∀ σ ∈ G, ∀ q, p (σ q) = p q) (Good : (Q → ZMod 2) → Prop)
    (hGood : ∀ v, C.IsLogical v → ∃ σ ∈ G, Good (permute σ v)) (h : ∃ w, C.IsLogical w) :
    ∃ v, C.IsCostMin (cost4 rows H p) v ∧ Good v :=
  Sector.exists_isCostMin_normalized (cost4 rows H p) G hG
    (fun σ hσ x => cost4_permute (hperm σ hσ) (hH σ hσ) (hp σ hσ) x) Good hGood h

/-- **Completeness theorem of code22 (section B.3), root part: the four WLOG choices
compose (section B.5).**  The analogue of `Code06.exists_lexMin_rooted` for the four-level
cost.  Hypotheses as there: `G` is the set of translations (symmetries of the sector that
permute the rows, preserve `H` and the fibre priorities, C22-R4), `hshort` is C22-R8–R10
(`gmax = 9` at `W = 52`), `hRoots` the completeness of the root enumeration modulo `G`
(C22-R12).  If a logical of weight `≤ W` exists, there are a member `v` of `𝓛**` of weight
`≤ W` and an enumerated root `R ⊆ supp v` with `|R| = k(v)`: exactly the object for which
C22-R13–R18 are stated (`hPk` of `prio_le_of_cyclic_replacement`, `mirror`). -/
theorem exists_isCostMin4_rooted {C : Sector Q} (rows : ι → Finset Q) (hK : C.K ≤ kerOf rows)
    (hsq : SquareFree rows) (H : Finset Q) (p : Q → ℕ) (G : Set (Equiv.Perm Q))
    (hGne : G.Nonempty) (hG : ∀ σ ∈ G, C.IsAut σ) (hperm : ∀ σ ∈ G, PermutesRows rows σ)
    (hH : ∀ σ ∈ G, ∀ q, σ q ∈ H ↔ q ∈ H) (hp : ∀ σ ∈ G, ∀ q, p (σ q) = p q) {W gmax : ℕ}
    (hshort : ∀ L : Finset Q, L.Nonempty → (∀ i, Even (L ∩ rows i).card) → L.card ≤ W →
      HasPolygon rows L gmax)
    (Roots : Set (Finset Q))
    (hRoots : ∀ (x : Q ⊕ ι) (c : (tanner rows univ).Walk x x), c.IsCycle → Chordless rows c →
      c.length ≤ 2 * gmax → ∃ σ ∈ G, (qubitsOf c).map σ.toEmbedding ∈ Roots)
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsCostMin (cost4 rows H p) v ∧ wt v ≤ W ∧ ∃ R ∈ Roots, R ⊆ supp v ∧
      polyGirth rows (supp v) = R.card := by
  obtain ⟨w, hw, hwW⟩ := h
  have hGood : ∀ v, C.IsLogical v → ∃ σ ∈ G, (wt (permute σ v) ≤ W → ∃ R ∈ Roots,
      R ⊆ supp (permute σ v) ∧ polyGirth rows (supp (permute σ v)) = R.card) := by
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
      have h2 := two_mul_card_qubitsOf hc
      have hpoly : HasPolygon rows (supp v) (qubitsOf c).card := ⟨x, c, hc, by omega⟩
      have hk : polyGirth rows (supp v) = (qubitsOf c).card := by
        apply le_antisymm (polyGirth_le hpoly)
        obtain ⟨y, c', hc', hl'⟩ := hasPolygon_polyGirth hpoly
        have h3 := hmin y c' hc'
        omega
      refine ⟨σ, hσG, fun _ => ⟨(qubitsOf c).map σ.toEmbedding, hσR, ?_, ?_⟩⟩
      · intro q hq
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.1 hq
        rw [mem_supp]
        show permute σ v (σ q0) ≠ 0
        rw [permute_apply]
        exact mem_supp.1 (mem_of_inl_mem_support_cycle hc (mem_qubitsOf.1 hq0))
      · rw [supp_permute, polyGirth_map (hperm σ hσG), hk, Finset.card_map]
    · obtain ⟨σ, hσ⟩ := hGne
      refine ⟨σ, hσ, fun h' => ?_⟩
      rw [wt_permute] at h'
      exact absurd h' hwt
  obtain ⟨v, hv, hgood⟩ := exists_isCostMin4_normalized (rows := rows) (H := H) (p := p) G hG
    hperm hH hp (fun v => wt v ≤ W → ∃ R ∈ Roots, R ⊆ supp v ∧
      polyGirth rows (supp v) = R.card) hGood ⟨w, hw⟩
  have hwt : wt v ≤ W := le_trans ((IsCostMin4.proj hv).1.isMinLogical.2 w hw) hwW
  exact ⟨v, hv, hwt, hgood hwt⟩

/-! ### C22-R13, C22-R17: partial improvement -/

theorem eq_indicator_sdiff_add {v : Q → ZMod 2} {s : Finset Q} (hs : s ⊆ supp v) :
    v = indicator (supp v \ s) + indicator s := by
  apply eq_of_supp_eq
  ext q
  rw [mem_supp_add, supp_indicator, supp_indicator]
  simp only [Finset.mem_sdiff]
  constructor
  · intro hq
    by_cases hqs : q ∈ s
    · exact Or.inr ⟨fun h => h.2 hqs, hqs⟩
    · exact Or.inl ⟨⟨hq, hqs⟩, hqs⟩
  · rintro (⟨⟨hq, _⟩, _⟩ | ⟨_, hqs⟩)
    · exact hq
    · exact hs hqs

theorem blockWt_indicator (H s : Finset Q) : Sector.blockWt H (indicator s) = (s ∩ H).card := by
  unfold Sector.blockWt
  rw [supp_indicator]

/-- **C22-R13 / C22-R17 (partial improvement, "T22-2").**  Let `v ∈ 𝓛*`, `g` a stabilizer and
`s ⊆ supp v`.  Then `|s + g| ≥ |s|`.  If `|s + g| = |s|`, the rest `E = supp v ∖ s` is
disjoint from `s + g`, `v + g = E ⊔ (s + g)`, `|(s + g) ∩ H| ≥ |s ∩ H|`, and if also
`|(s + g) ∩ H| = |s ∩ H|` then `v + g ∈ 𝓛*`. -/
theorem partial_improvement {C : Sector Q} {H : Finset Q} {v g : Q → ZMod 2}
    (hv : C.IsCostMin (Sector.lexCost (Sector.blockWt H)) v) (hg : g ∈ C.S) {s : Finset Q}
    (hs : s ⊆ supp v) :
    s.card ≤ wt (indicator s + g) ∧
    (wt (indicator s + g) = s.card →
      Disjoint (supp v \ s) (supp (indicator s + g)) ∧
      supp (v + g) = (supp v \ s) ∪ supp (indicator s + g) ∧
      (s ∩ H).card ≤ Sector.blockWt H (indicator s + g) ∧
      (Sector.blockWt H (indicator s + g) = (s ∩ H).card →
        C.IsCostMin (Sector.lexCost (Sector.blockWt H)) (v + g))) := by
  have e0 := eq_indicator_sdiff_add hs
  have hvab : v + g = indicator (supp v \ s) + (indicator s + g) := by
    rw [← add_assoc, ← e0]
  have w1 := wt_add_add_two_mul_inter (indicator (supp v \ s)) (indicator s + g)
  rw [← hvab, supp_indicator] at w1
  have hwa : wt (indicator (supp v \ s)) = (supp v \ s).card := by
    unfold wt
    rw [supp_indicator]
  have hcard := Finset.card_sdiff_add_card_eq_card hs
  have hwv : wt v = (supp v \ s).card + s.card := by
    unfold wt
    omega
  have hmin := hv.isMinLogical.2 (v + g) (hv.1.add_stab hg)
  refine ⟨by omega, fun heq => ?_⟩
  have hinter : (supp v \ s) ∩ supp (indicator s + g) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  have hdisj : Disjoint (supp v \ s) (supp (indicator s + g)) :=
    Finset.disjoint_iff_inter_eq_empty.2 hinter
  have hwvg : wt (v + g) = wt v := by
    rw [hinter, Finset.card_empty] at w1
    omega
  have hsupp : supp (v + g) = (supp v \ s) ∪ supp (indicator s + g) := by
    ext q
    rw [hvab, mem_supp_add, supp_indicator, Finset.mem_union]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨h, fun h' => Finset.disjoint_left.1 hdisj h h'⟩
      · exact Or.inr ⟨fun h' => Finset.disjoint_left.1 hdisj h' h, h⟩
  have b1 := Sector.blockWt_add_add_two_mul_inter H (indicator (supp v \ s)) (indicator s + g)
  rw [← hvab, supp_indicator, hinter, Finset.empty_inter, Finset.card_empty,
    blockWt_indicator] at b1
  have b2 := Sector.blockWt_add_add_two_mul_inter H (indicator (supp v \ s)) (indicator s)
  have hEs : (supp v \ s) ∩ s = ∅ := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    exact fun h => h.1.2 h.2
  rw [← e0, supp_indicator, supp_indicator, hEs, Finset.empty_inter, Finset.card_empty,
    blockWt_indicator, blockWt_indicator] at b2
  have htie : Sector.blockWt H v ≤ Sector.blockWt H (v + g) := by
    rcases Sector.lexCost_le_iff.1 (hv.le_add_stab hg) with h | ⟨_, h⟩
    · omega
    · exact h
  refine ⟨hdisj, hsupp, by omega, fun hbw => ?_⟩
  have hcost : Sector.lexCost (Sector.blockWt H) (v + g)
      = Sector.lexCost (Sector.blockWt H) v := by
    unfold Sector.lexCost
    have hb : Sector.blockWt H (v + g) = Sector.blockWt H v := by omega
    rw [hwvg, hb]
  exact ⟨hv.1.add_stab hg, fun w hw => by rw [hcost]; exact hv.2 w hw⟩

/-- **C22-R13 (tests 1, 2 of `localMinimum`), C22-R17 (`chainImproves`).**  For `v ∈ 𝓛*`, a
stabilizer `g` and `s ⊆ supp v`, the pair `(|s + g|, |(s + g) ∩ H|)` is not lexicographically
smaller than `(|s|, |s ∩ H|)`: a partial support (a root, or the selected set of a node) that
some sum of generators improves is in no member of `𝓛*`. -/
theorem partial_improvement_le {C : Sector Q} {H : Finset Q} {v g : Q → ZMod 2}
    (hv : C.IsCostMin (Sector.lexCost (Sector.blockWt H)) v) (hg : g ∈ C.S) {s : Finset Q}
    (hs : s ⊆ supp v) :
    Sector.lexCost (Sector.blockWt H) (indicator s)
      ≤ Sector.lexCost (Sector.blockWt H) (indicator s + g) := by
  obtain ⟨h1, h2⟩ := partial_improvement hv hg hs
  have hws : wt (indicator s) = s.card := by
    unfold wt
    rw [supp_indicator]
  rw [Sector.lexCost_le_iff, hws, blockWt_indicator]
  rcases Nat.lt_or_ge s.card (wt (indicator s + g)) with h | h
  · exact Or.inl h
  · have heq : wt (indicator s + g) = s.card := le_antisymm h h1
    exact Or.inr ⟨heq.symm, (h2 heq).2.2.1⟩

/-! ### C22-R14: rejection by a cyclic replacement of lower priority -/

/-- **C22-R14 ("T22-3"; third test of `localMinimum`, `search.cpp:203-217`).**  Let
`v ∈ 𝓛**`, `P ⊆ supp v` with `|P| = k(v)` (a shortest polygon), and `g` a stabilizer with
`|P + g| = |P|`, `|(P + g) ∩ H| = |P ∩ H|`.  If `P + g` contains a polygon, then
`π(P + g) ≥ π(P)`: a root for which `cyclic && sum < pi` is in no member of `𝓛**`. -/
theorem prio_le_of_cyclic_replacement {C : Sector Q} {rows : ι → Finset Q} {H : Finset Q}
    {p : Q → ℕ} {v g : Q → ZMod 2} (hv : C.IsCostMin (cost4 rows H p) v) (hg : g ∈ C.S)
    {P : Finset Q} (hP : P ⊆ supp v) (hPk : polyGirth rows (supp v) = P.card)
    (hwt : wt (indicator P + g) = P.card)
    (hbw : Sector.blockWt H (indicator P + g) = (P ∩ H).card)
    (hcyc : ∃ n, HasPolygon rows (supp (indicator P + g)) n) :
    ∑ q ∈ P, p q ≤ ∑ q ∈ supp (indicator P + g), p q := by
  obtain ⟨hv2, hk, hpr⟩ := IsCostMin4.proj hv
  obtain ⟨-, h2⟩ := partial_improvement hv2 hg hP
  obtain ⟨hdisj, hsupp, -, hmin'⟩ := h2 hwt
  have hL' := hmin' hbw
  obtain ⟨n, hn⟩ := hcyc
  have hpoly : HasPolygon rows (supp (v + g)) P.card := by
    have h3 := hasPolygon_card_of_hasPolygon hn
    have h4 : (supp (indicator P + g)).card = P.card := hwt
    rw [h4] at h3
    exact h3.mono (by rw [hsupp]; exact Finset.subset_union_right) le_rfl
  have hk1 := polyGirth_le hpoly
  have hk2 := hk (v + g) hL'
  have hkeq : polyGirth rows (supp (v + g)) = polyGirth rows (supp v) := by omega
  have h5 := hpr (v + g) hL' hkeq
  unfold prio at h5
  rw [hsupp, Finset.sum_union hdisj, ← Finset.sum_sdiff hP] at h5
  omega

/-! ### C22-R15: mirrors -/

/-- **C22-R15 ("T22-4"; `search.cpp:218`, `:438-449`).**  Let `v ∈ 𝓛**`, `P ⊆ supp v` with
`|P| = k(v)`, and `g` a stabilizer with `(|P + g|, |(P + g) ∩ H|) = (|P|, |P ∩ H|)`.  With
`alt = P + g` and `E = supp v ∖ P`: `E` is disjoint from `alt`, `v + g = alt ⊔ E` is a member
of `𝓛*`, and it contains no polygon with fewer than `|P|` qubits. -/
theorem mirror {C : Sector Q} {rows : ι → Finset Q} {H : Finset Q} {p : Q → ℕ}
    {v g : Q → ZMod 2} (hv : C.IsCostMin (cost4 rows H p) v) (hg : g ∈ C.S) {P : Finset Q}
    (hP : P ⊆ supp v) (hPk : polyGirth rows (supp v) = P.card)
    (hwt : wt (indicator P + g) = P.card)
    (hbw : Sector.blockWt H (indicator P + g) = (P ∩ H).card) :
    Disjoint (supp v \ P) (supp (indicator P + g)) ∧
    supp (v + g) = (supp v \ P) ∪ supp (indicator P + g) ∧
    C.IsCostMin (Sector.lexCost (Sector.blockWt H)) (v + g) ∧
    ¬ HasPolygon rows (supp (v + g)) (P.card - 1) := by
  obtain ⟨hv2, hk, -⟩ := IsCostMin4.proj hv
  obtain ⟨-, h2⟩ := partial_improvement hv2 hg hP
  obtain ⟨hdisj, hsupp, -, hmin'⟩ := h2 hwt
  have hL' := hmin' hbw
  refine ⟨hdisj, hsupp, hL', fun hpoly => ?_⟩
  have hk1 := polyGirth_le hpoly
  have hk2 := hk (v + g) hL'
  have h0 : P.card = 0 := by omega
  obtain ⟨x, c, hc, hl⟩ := hpoly
  have h3 := hc.three_le_length
  omega

/-- **C22-R15 (what a mirror tree may test).**  In the situation of `mirror`, let `F ⊆ E` be
the qubits added so far and `x ∈ E` a further qubit of `v`.  Then `x ∉ alt`; relative to the
selected set `alt ∪ F` of the mirror, no generator `g'` forbids `x` (monotone majority and tie
rule, C6-R6, for the member `v + g` of `𝓛*`); and `alt ∪ F ∪ {x}` contains no polygon with
fewer than `|P|` qubits (C6-R15).  So a qubit of the tracked logical passes `legal` and
`makesShortCycle` in every mirror. -/
theorem mirror_extension {C : Sector Q} {rows : ι → Finset Q} {H : Finset Q} {p : Q → ℕ}
    {v g : Q → ZMod 2} (hv : C.IsCostMin (cost4 rows H p) v) (hg : g ∈ C.S) {P : Finset Q}
    (hP : P ⊆ supp v) (hPk : polyGirth rows (supp v) = P.card)
    (hwt : wt (indicator P + g) = P.card)
    (hbw : Sector.blockWt H (indicator P + g) = (P ∩ H).card) {F : Finset Q}
    (hF : F ⊆ supp v \ P) {x : Q} (hx : x ∈ supp v \ P) :
    x ∉ supp (indicator P + g) ∧
    ¬ HasPolygon rows (insert x (supp (indicator P + g) ∪ F)) (P.card - 1) ∧
    ∀ g' ∈ C.S, x ∈ supp g' →
      ¬ (wt g' < 2 * (insert x ((supp (indicator P + g) ∪ F) ∩ supp g')).card ∨
        (2 * (insert x ((supp (indicator P + g) ∪ F) ∩ supp g')).card = wt g' ∧
          Sector.blockWt H g'
            < 2 * (insert x ((supp (indicator P + g) ∪ F) ∩ supp g') ∩ H).card)) := by
  obtain ⟨hdisj, hsupp, hL', hgirth⟩ := mirror hv hg hP hPk hwt hbw
  have hsub : supp (indicator P + g) ∪ F ⊆ supp (v + g) := by
    rw [hsupp]
    exact Finset.union_subset Finset.subset_union_right (hF.trans Finset.subset_union_left)
  have hxv : x ∈ supp (v + g) := by
    rw [hsupp]
    exact Finset.mem_union_left _ hx
  refine ⟨fun h => Finset.disjoint_left.1 hdisj hx h, fun hpoly => hgirth ?_, ?_⟩
  · exact hpoly.mono (Finset.insert_subset hxv hsub) le_rfl
  · intro g' hg' hxg' hforb
    exact mem_supp.1 hxv (eq_zero_of_forbidden hL' hg' hsub hxg' hforb)

/-- **C22-R15 (loading a mirror, and every later step).**  In the situation of `mirror`, for
any selected set `s'` inside the replacement logical `v + g` (the qubits of `alt` loaded so
far, or `alt ∪ F`) and any further qubit `x` of `v + g` (a qubit of `alt`, or of `E`): adding
`x` creates no polygon with fewer than `|P|` qubits, and no generator forbids `x`.  So neither
loading `alt` qubit by qubit (`search.cpp:444`) nor replaying an `add` of the main tree can
fail for the tracked logical. -/
theorem mirror_legal {C : Sector Q} {rows : ι → Finset Q} {H : Finset Q} {p : Q → ℕ}
    {v g : Q → ZMod 2} (hv : C.IsCostMin (cost4 rows H p) v) (hg : g ∈ C.S) {P : Finset Q}
    (hP : P ⊆ supp v) (hPk : polyGirth rows (supp v) = P.card)
    (hwt : wt (indicator P + g) = P.card)
    (hbw : Sector.blockWt H (indicator P + g) = (P ∩ H).card) {s' : Finset Q}
    (hs' : s' ⊆ supp (v + g)) {x : Q} (hx : x ∈ supp (v + g)) :
    ¬ HasPolygon rows (insert x s') (P.card - 1) ∧
    ∀ g' ∈ C.S, x ∈ supp g' →
      ¬ (wt g' < 2 * (insert x (s' ∩ supp g')).card ∨
        (2 * (insert x (s' ∩ supp g')).card = wt g' ∧
          Sector.blockWt H g' < 2 * (insert x (s' ∩ supp g') ∩ H).card)) := by
  obtain ⟨-, -, hL', hgirth⟩ := mirror hv hg hP hPk hwt hbw
  refine ⟨fun hpoly => hgirth (hpoly.mono (Finset.insert_subset hx hs') le_rfl), ?_⟩
  intro g' hg' hxg' hforb
  exact mem_supp.1 hx (eq_zero_of_forbidden hL' hg' hs' hxg' hforb)

/-! ### C22-R16: the pair rule -/

/-- **C22-R16 ("T22-5"; `search.cpp:306-321`).**  Let `v ∈ 𝓛*`, and let `a`, `b` be two
generator rows meeting in exactly one qubit `p` (H3s).  Let `s ⊆ supp v` be the selected set
with `p ∉ s`, and `q ∉ s` a qubit of `v` on `a` other than `p`.  With
`u = |s ∩ a| + 1 + |s ∩ b|`:  `2 u ≤ |a| + |b| - 2` (for rows of weight 6: `u ≤ 5`), and in
case of equality `2 |(s ∪ {q}) ∩ (a ∪ b) ∩ H| ≤ |a ∩ H| + |b ∩ H| - 2 [p ∈ H]`.
This is `Code06.monotone_majority` for the stabilizer `a + b`. -/
theorem pair_rule {C : Sector Q} {H : Finset Q} {v : Q → ZMod 2}
    (hv : C.IsCostMin (Sector.lexCost (Sector.blockWt H)) v) {a b : Finset Q}
    (ha : indicator a ∈ C.S) (hb : indicator b ∈ C.S) {p : Q} (hab : a ∩ b = {p})
    {s : Finset Q} (hs : s ⊆ supp v) {q : Q} (hqv : q ∈ supp v) (hqs : q ∉ s) (hqa : q ∈ a)
    (hqp : q ≠ p) (hps : p ∉ s) :
    2 * ((s ∩ a).card + 1 + (s ∩ b).card) ≤ a.card + b.card - 2 ∧
    (2 * ((s ∩ a).card + 1 + (s ∩ b).card) = a.card + b.card - 2 →
      2 * (insert q s ∩ (a ∪ b) ∩ H).card
        ≤ (a ∩ H).card + (b ∩ H).card - 2 * (if p ∈ H then 1 else 0)) := by
  have hg : indicator a + indicator b ∈ C.S := C.S.add_mem ha hb
  have hmemab : ∀ z, z ∈ a → z ∈ b → z = p := by
    intro z hza hzb
    have h1 : z ∈ a ∩ b := Finset.mem_inter.2 ⟨hza, hzb⟩
    rw [hab] at h1
    exact Finset.mem_singleton.1 h1
  have hwg := wt_add_add_two_mul_inter (indicator a) (indicator b)
  rw [supp_indicator, supp_indicator, hab, Finset.card_singleton] at hwg
  have hwa : wt (indicator a) = a.card := by
    unfold wt
    rw [supp_indicator]
  have hwb : wt (indicator b) = b.card := by
    unfold wt
    rw [supp_indicator]
  have hbg := Sector.blockWt_add_add_two_mul_inter H (indicator a) (indicator b)
  rw [supp_indicator, supp_indicator, hab, blockWt_indicator, blockWt_indicator] at hbg
  have hpH : ({p} ∩ H : Finset Q).card = if p ∈ H then 1 else 0 := by
    by_cases h : p ∈ H
    · rw [Finset.singleton_inter_of_mem h, Finset.card_singleton]
      simp [h]
    · rw [Finset.singleton_inter_of_notMem h, Finset.card_empty]
      simp [h]
  have hsub : insert q s ∩ (a ∪ b) ⊆ supp v ∩ supp (indicator a + indicator b) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.1 hz
    have hzv : z ∈ supp v := by
      rcases Finset.mem_insert.1 hz1 with rfl | h
      · exact hqv
      · exact hs h
    have hzp : z ≠ p := by
      rcases Finset.mem_insert.1 hz1 with rfl | h
      · exact hqp
      · exact fun h' => hps (h' ▸ h)
    refine Finset.mem_inter.2 ⟨hzv, ?_⟩
    rw [mem_supp_add, supp_indicator, supp_indicator]
    rcases Finset.mem_union.1 hz2 with h | h
    · exact Or.inl ⟨h, fun h' => hzp (hmemab z h h')⟩
    · exact Or.inr ⟨fun h' => hzp (hmemab z h' h), h⟩
  have hU : insert q s ∩ (a ∪ b) = insert q ((s ∩ a) ∪ (s ∩ b)) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hz, hz2⟩
      · exact Or.inl rfl
      · rcases hz2 with h | h
        · exact Or.inr (Or.inl ⟨hz, h⟩)
        · exact Or.inr (Or.inr ⟨hz, h⟩)
    · rintro (rfl | ⟨hz, h⟩ | ⟨hz, h⟩)
      · exact ⟨Or.inl rfl, Or.inl hqa⟩
      · exact ⟨Or.inr hz, Or.inl h⟩
      · exact ⟨Or.inr hz, Or.inr h⟩
  have hdisj : Disjoint (s ∩ a) (s ∩ b) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := hmemab z (Finset.mem_inter.1 hz1).2 (Finset.mem_inter.1 hz2).2
    exact hps (h1 ▸ (Finset.mem_inter.1 hz1).1)
  have hqU : q ∉ (s ∩ a) ∪ (s ∩ b) := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hqs (Finset.mem_inter.1 h).1
    · exact hqs (Finset.mem_inter.1 h).1
  have hUcard : (insert q s ∩ (a ∪ b)).card = (s ∩ a).card + 1 + (s ∩ b).card := by
    rw [hU, Finset.card_insert_of_notMem hqU, Finset.card_union_of_disjoint hdisj]
    omega
  obtain ⟨h1, h2⟩ := monotone_majority hv hg hsub
  rw [hUcard] at h1 h2
  refine ⟨by omega, fun heq => ?_⟩
  have h3 := h2 (by omega)
  omega

/-! ### C22-R18: priced spoke trees -/

section GraphTools

variable {V : Type*} {G : SimpleGraph V}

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

/-- Prolonging a path backwards by two steps `a — b — c` gives a path, when the path from `c`
does not start with the step to `b` and no cycle of length `≤ |w| + 2` exists. -/
theorem isPath_cons_cons {g : ℕ}
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length) {a b c y : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) {w : G.Walk c y} (hw : w.IsPath)
    (hfirst : w.getVert 1 ≠ b) (hlen : w.length + 2 < g) :
    (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc w)).IsPath := by
  classical
  have hb : b ∉ w.support := by
    intro hb
    have hp := hw.takeUntil hb
    have he := Moore.isPath_edge hbc.symm
    have hle := w.length_takeUntil_le_length hb
    by_cases hEq : w.takeUntil b hb = SimpleGraph.Walk.cons hbc.symm SimpleGraph.Walk.nil
    · apply hfirst
      have h1 : (w.takeUntil b hb).getVert 1 = w.getVert 1 :=
        SimpleGraph.Walk.getVert_takeUntil hb (by rw [hEq]; simp)
      rw [← h1, hEq]
      simp
    · have h2 := path_unique hg hp he (by
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        omega)
      exact hEq h2
  have ha : a ∉ w.support := by
    intro ha
    have hp := hw.takeUntil ha
    have he := isPath2 hbc.symm hab.symm (Ne.symm hac)
    have hle := w.length_takeUntil_le_length ha
    have h2 := path_unique hg hp he (by
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
      omega)
    apply hfirst
    have h1 : (w.takeUntil a ha).getVert 1 = w.getVert 1 :=
      SimpleGraph.Walk.getVert_takeUntil ha (by rw [h2]; simp)
    rw [← h1, h2]
    simp
  refine (hw.cons hb).cons ?_
  rw [SimpleGraph.Walk.support_cons]
  intro h
  rcases List.mem_cons.1 h with h | h
  · exact hab.ne h
  · exact ha h

end GraphTools

/-- Binary trees with qubit labels: the shape of the "R-trees" of `moore.hpp`. -/
inductive BTree (Q : Type*) where
  | leaf : Q → BTree Q
  | node : Q → BTree Q → BTree Q → BTree Q

/-- The labels of a tree, with multiplicity. -/
def BTree.labels : BTree Q → List Q
  | .leaf x => [x]
  | .node x l r => x :: (l.labels ++ r.labels)

/-- `IsSpokeTree rows L t p e R`: `t` is an *R-tree below the check `e` of the qubit `p`* for
the set `L` (rule catalogue, C22-R18): the root label lies in `L`, on the check `e`, and
differs from `p`; a node at depth `< R` has two children, which lie on two different checks
of the node other than the check joining the node to its parent, and differ from the node;
the leaves are at depth `R`.  For a spoke `(qᵢ, cᵢ)` of the root polygon,
`IsSpokeTree rows L t qᵢ cᵢ R` is "`t` is an R-tree below spoke `i` for `L`". -/
def IsSpokeTree (rows : ι → Finset Q) (L : Finset Q) : BTree Q → Q → ι → ℕ → Prop
  | .leaf x, p, e, R => R = 1 ∧ x ∈ L ∧ x ∈ rows e ∧ x ≠ p
  | .node x l r, p, e, R => x ∈ L ∧ x ∈ rows e ∧ x ≠ p ∧
      ∃ (R' : ℕ) (e₁ e₂ : ι), R = R' + 1 ∧ e₁ ≠ e ∧ e₂ ≠ e ∧ e₁ ≠ e₂ ∧ x ∈ rows e₁ ∧
        x ∈ rows e₂ ∧ IsSpokeTree rows L l x e₁ R' ∧ IsSpokeTree rows L r x e₂ R'

theorem isSpokeTree_leaf {rows : ι → Finset Q} {L : Finset Q} {x p : Q} {e : ι} {R : ℕ} :
    IsSpokeTree rows L (.leaf x) p e R ↔ R = 1 ∧ x ∈ L ∧ x ∈ rows e ∧ x ≠ p := Iff.rfl

theorem isSpokeTree_node {rows : ι → Finset Q} {L : Finset Q} {x p : Q} {l r : BTree Q}
    {e : ι} {R : ℕ} :
    IsSpokeTree rows L (.node x l r) p e R ↔ x ∈ L ∧ x ∈ rows e ∧ x ≠ p ∧
      ∃ (R' : ℕ) (e₁ e₂ : ι), R = R' + 1 ∧ e₁ ≠ e ∧ e₂ ≠ e ∧ e₁ ≠ e₂ ∧ x ∈ rows e₁ ∧
        x ∈ rows e₂ ∧ IsSpokeTree rows L l x e₁ R' ∧ IsSpokeTree rows L r x e₂ R' := Iff.rfl

/-- The labels of an R-tree for `L` lie in `L`. -/
theorem IsSpokeTree.labels_subset {rows : ι → Finset Q} {L : Finset Q} {t : BTree Q} :
    ∀ {p : Q} {e : ι} {R : ℕ}, IsSpokeTree rows L t p e R → ∀ y ∈ t.labels, y ∈ L := by
  induction t with
  | leaf x =>
    intro p e R h y hy
    rw [isSpokeTree_leaf] at h
    have hy' : y = x := by simpa [BTree.labels] using hy
    rw [hy']
    exact h.2.1
  | node x l r ihl ihr =>
    intro p e R h y hy
    rw [isSpokeTree_node] at h
    obtain ⟨hxL, -, -, R', e₁, e₂, -, -, -, -, -, -, hl, hr⟩ := h
    simp only [BTree.labels, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact hxL
    · exact ihl hl y hy
    · exact ihr hr y hy

theorem exists_two_other_rows [Fintype ι] {rows : ι → Finset Q} {x : Q}
    (hdeg : 3 ≤ (univ.filter fun i => x ∈ rows i).card) (e : ι) :
    ∃ e₁ e₂, e₁ ≠ e ∧ e₂ ≠ e ∧ e₁ ≠ e₂ ∧ x ∈ rows e₁ ∧ x ∈ rows e₂ := by
  classical
  have h1 := Finset.pred_card_le_card_erase (s := univ.filter fun i => x ∈ rows i) (a := e)
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.1
    (by omega : 1 < ((univ.filter fun i => x ∈ rows i).erase e).card)
  exact ⟨e₁, e₂, Finset.ne_of_mem_erase he₁, Finset.ne_of_mem_erase he₂, hne,
    (Finset.mem_filter.1 (Finset.mem_of_mem_erase he₁)).2,
    (Finset.mem_filter.1 (Finset.mem_of_mem_erase he₂)).2⟩

/-- **C22-R18, existence of the tree of the target.**  Let every qubit of `L` lie on at least
3 rows, let `π` be a pairing of `L`, and let every cycle of the Tanner graph restricted to `L`
have length at least `g`.  For `4 m < g`, a qubit `p ∈ L` and a row `e ∋ p`, following the
pairing from `p` through `e` and then all non-backtracking continuations to depth `m + 1`
gives an `(m+1)`-tree below the check `e` of `p` for `L` whose labels are pairwise different
and different from `p`; each label is the end of a path of the restricted Tanner graph from
`p` of length `≤ 2 (m + 1)` starting with the step to `e`. -/
theorem exists_spoke_tree [Fintype ι] {rows : ι → Finset Q} {L : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card) {π : ι → Q → Q}
    (hπ : IsPairing rows L π) {g : ℕ}
    (hg : ∀ (x : Q ⊕ ι) (c : (tanner rows L).Walk x x), c.IsCycle → g ≤ c.length) :
    ∀ m, 4 * m < g → ∀ (p : Q) (e : ι), p ∈ L → p ∈ rows e →
      ∃ t : BTree Q, IsSpokeTree rows L t p e (m + 1) ∧
        (∀ y ∈ t.labels, ∃ w : (tanner rows L).Walk (Sum.inl p) (Sum.inl y),
          w.IsPath ∧ w.length ≤ 2 * (m + 1) ∧ w.getVert 1 = Sum.inr e) ∧
        t.labels.Nodup ∧ p ∉ t.labels := by
  intro m
  induction m with
  | zero =>
    intro _ p e hpL hpe
    obtain ⟨hxL, hxe⟩ := hπ.mem e p hpL hpe
    have hxp := hπ.ne e p hpL hpe
    have a1 : (tanner rows L).Adj (Sum.inl p) (Sum.inr e) := ⟨hpL, hpe⟩
    have a2 : (tanner rows L).Adj (Sum.inr e) (Sum.inl (π e p)) := ⟨hxL, hxe⟩
    have hpx : (Sum.inl p : Q ⊕ ι) ≠ Sum.inl (π e p) := fun h => hxp (Sum.inl.inj h).symm
    refine ⟨BTree.leaf (π e p), isSpokeTree_leaf.2 ⟨rfl, hxL, hxe, hxp⟩, ?_, ?_, ?_⟩
    · intro y hy
      have hy' : y = π e p := by simpa [BTree.labels] using hy
      subst hy'
      exact ⟨.cons a1 (.cons a2 .nil), isPath2 a1 a2 hpx, by simp, rfl⟩
    · simp [BTree.labels]
    · simpa [BTree.labels] using hxp.symm
  | succ m ih =>
    intro hm p e hpL hpe
    obtain ⟨hxL, hxe⟩ := hπ.mem e p hpL hpe
    have hxp := hπ.ne e p hpL hpe
    obtain ⟨e₁, e₂, h1e, h2e, h12, hx1, hx2⟩ := exists_two_other_rows (hdeg _ hxL) e
    obtain ⟨l, hl, hlw, hlnd, hlx⟩ := ih (by omega) (π e p) e₁ hxL hx1
    obtain ⟨r, hr, hrw, hrnd, hrx⟩ := ih (by omega) (π e p) e₂ hxL hx2
    have a1 : (tanner rows L).Adj (Sum.inl p) (Sum.inr e) := ⟨hpL, hpe⟩
    have a2 : (tanner rows L).Adj (Sum.inr e) (Sum.inl (π e p)) := ⟨hxL, hxe⟩
    have hpx : (Sum.inl p : Q ⊕ ι) ≠ Sum.inl (π e p) := fun h => hxp (Sum.inl.inj h).symm
    -- a label of a subtree is not `p`
    have hnotp : ∀ (e' : ι), e' ≠ e → ∀ w : (tanner rows L).Walk (Sum.inl (π e p)) (Sum.inl p),
        w.IsPath → w.length ≤ 2 * (m + 1) → w.getVert 1 = Sum.inr e' → False := by
      intro e' he' w hw hwl hw1
      have h2 := path_unique hg hw (isPath2 a2.symm a1.symm (Ne.symm hpx)) (by
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        omega)
      rw [h2] at hw1
      exact he' (Sum.inr.inj hw1).symm
    refine ⟨BTree.node (π e p) l r, isSpokeTree_node.2
      ⟨hxL, hxe, hxp, m + 1, e₁, e₂, rfl, h1e, h2e, h12, hx1, hx2, hl, hr⟩, ?_, ?_, ?_⟩
    · intro y hy
      simp only [BTree.labels, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · exact ⟨.cons a1 (.cons a2 .nil), isPath2 a1 a2 hpx, by simp, rfl⟩
      · obtain ⟨w, hw, hwl, hw1⟩ := hlw y hy
        refine ⟨.cons a1 (.cons a2 w), isPath_cons_cons hg a1 a2 hpx hw ?_ (by omega), ?_, rfl⟩
        · rw [hw1]
          exact fun h => h1e (Sum.inr.inj h)
        · simp only [SimpleGraph.Walk.length_cons]
          omega
      · obtain ⟨w, hw, hwl, hw1⟩ := hrw y hy
        refine ⟨.cons a1 (.cons a2 w), isPath_cons_cons hg a1 a2 hpx hw ?_ (by omega), ?_, rfl⟩
        · rw [hw1]
          exact fun h => h2e (Sum.inr.inj h)
        · simp only [SimpleGraph.Walk.length_cons]
          omega
    · show (π e p :: (l.labels ++ r.labels)).Nodup
      refine List.nodup_cons.2 ⟨fun h => (List.mem_append.1 h).elim hlx hrx,
        List.Nodup.append hlnd hrnd fun y hy1 hy2 => ?_⟩
      obtain ⟨w1, hw1, hw1l, hw11⟩ := hlw y hy1
      obtain ⟨w2, hw2, hw2l, hw21⟩ := hrw y hy2
      have h2 := path_unique hg hw1 hw2 (by omega)
      rw [h2, hw21] at hw11
      exact h12 (Sum.inr.inj hw11).symm
    · show p ∉ π e p :: (l.labels ++ r.labels)
      intro h
      rcases List.mem_cons.1 h with h | h
      · exact hxp h.symm
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨w, hw, hwl, hw1⟩ := hlw p h
          exact hnotp e₁ h1e w hw hwl hw1
        · obtain ⟨w, hw, hwl, hw1⟩ := hrw p h
          exact hnotp e₂ h2e w hw hwl hw1

/-- The price of a tree for spoke `i`: the sum of `price x i` over the nodes whose label `x`
is outside the root polygon `P` (`moore.hpp`, `dp`; a qubit of `P` has price 0). -/
def treeCost {κ : Type*} (P : Finset Q) (price : Q → κ → ℕ) (i : κ) (t : BTree Q) : ℕ :=
  ((t.labels.filter fun x => x ∉ P).map fun x => price x i).sum

/-- **C22-R18 (priced spoke trees, "T22-6"; `moore.hpp:1-86`).**  Let every qubit of the
zero-syndrome set `L` lie on at least 3 rows, `P ⊆ L`, `R ≥ 1`, and let no polygon inside `L`
have `2 (R - 1)` qubits or fewer (`2 (R - 1) < k(L)`).  Let `(q i, c i)` (`i : κ`) be the
spokes: qubits of `L` with one of their rows.  Let `price x i` be natural numbers with
`Σ_i price x i ≤ U` for every `x ∉ P` (`U = UNIT`).  Let `m i` be at most the price of every
`R`-tree below spoke `i` for `L` whose labels are pairwise different and different from `q i`
(this is what the minimum over the enumerated AND-OR structure of `build`/`dp` guarantees,
because that structure contains every such tree of the target).  Then
`U |P| + Σ_i m i ≤ U |L|`.

H3 is not a hypothesis (inside `L` it follows from the absence of short polygons), and the
spokes need not belong to a polygon. -/
theorem priced_spoke_trees [Fintype ι] {rows : ι → Finset Q} {L P : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) (hPL : P ⊆ L) {R : ℕ} (hR : 1 ≤ R)
    (hgirth : ¬ HasPolygon rows L (2 * (R - 1))) {κ : Type*} [Fintype κ] (q : κ → Q)
    (c : κ → ι) (hspoke : ∀ i, q i ∈ L ∧ q i ∈ rows (c i)) (U : ℕ) (price : Q → κ → ℕ)
    (hprice : ∀ x, x ∉ P → ∑ i, price x i ≤ U) (m : κ → ℕ)
    (hm : ∀ (i : κ) (t : BTree Q), IsSpokeTree rows L t (q i) (c i) R → t.labels.Nodup →
      q i ∉ t.labels → m i ≤ treeCost P price i t) :
    U * P.card + ∑ i, m i ≤ U * L.card := by
  classical
  obtain ⟨π, hπ⟩ := exists_isPairing rows L hL
  have hg : ∀ (x : Q ⊕ ι) (c : (tanner rows L).Walk x x), c.IsCycle →
      2 * (2 * (R - 1)) + 1 ≤ c.length := fun x c hc => lt_length_of_not_hasPolygon hgirth c hc
  have hex : ∀ i, ∃ t : BTree Q, IsSpokeTree rows L t (q i) (c i) R ∧ t.labels.Nodup ∧
      q i ∉ t.labels := by
    intro i
    obtain ⟨t, ht, -, hnd, hq⟩ := exists_spoke_tree hdeg hπ hg (R - 1) (by omega) (q i) (c i)
      (hspoke i).1 (hspoke i).2
    have e : R - 1 + 1 = R := by omega
    rw [e] at ht
    exact ⟨t, ht, hnd, hq⟩
  choose t ht hnd hq using hex
  have hcost : ∀ i, m i ≤ ∑ x ∈ L \ P, price x i := by
    intro i
    have h1 := hm i (t i) (ht i) (hnd i) (hq i)
    have hnd' : ((t i).labels.filter fun x => x ∉ P).Nodup := (hnd i).filter _
    have h2 : treeCost P price i (t i)
        = ∑ x ∈ ((t i).labels.filter fun x => x ∉ P).toFinset, price x i := by
      unfold treeCost
      rw [List.sum_toFinset _ hnd']
    have hsub : ((t i).labels.filter fun x => x ∉ P).toFinset ⊆ L \ P := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filter] at hx
      refine Finset.mem_sdiff.2 ⟨(ht i).labels_subset x hx.1, ?_⟩
      simpa using hx.2
    rw [h2] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset hsub)
  have hsum : ∑ i, m i ≤ (L \ P).card * U := by
    calc ∑ i, m i ≤ ∑ i, ∑ x ∈ L \ P, price x i := Finset.sum_le_sum fun i _ => hcost i
      _ = ∑ x ∈ L \ P, ∑ i, price x i := Finset.sum_comm
      _ ≤ ∑ _x ∈ L \ P, U :=
        Finset.sum_le_sum fun x hx => hprice x (Finset.mem_sdiff.1 hx).2
      _ = (L \ P).card * U := by rw [Finset.sum_const, smul_eq_mul]
  have hc := Finset.card_sdiff_add_card_eq_card hPL
  calc U * P.card + ∑ i, m i ≤ U * P.card + (L \ P).card * U := Nat.add_le_add_left hsum _
    _ = U * ((L \ P).card + P.card) := by ring
    _ = U * L.card := by rw [hc]

/-- **C22-R18 (the cut, `search.cpp:453-460`).**  Under the hypotheses of
`priced_spoke_trees` with `U > 0`: if `U |P| + Σ_i m i > U W`, i.e. the bound
`⌈(UNIT |P| + Σ dp_i) / UNIT⌉` exceeds `W`, then `|L| > W`: no target of weight `≤ W` contains
the root. -/
theorem priced_spoke_trees_cut [Fintype ι] {rows : ι → Finset Q} {L P : Finset Q}
    (hdeg : ∀ q ∈ L, 3 ≤ (univ.filter fun i => q ∈ rows i).card)
    (hL : ∀ i, Even (L ∩ rows i).card) (hPL : P ⊆ L) {R : ℕ} (hR : 1 ≤ R)
    (hgirth : ¬ HasPolygon rows L (2 * (R - 1))) {κ : Type*} [Fintype κ] (q : κ → Q)
    (c : κ → ι) (hspoke : ∀ i, q i ∈ L ∧ q i ∈ rows (c i)) (U : ℕ) (price : Q → κ → ℕ)
    (hprice : ∀ x, x ∉ P → ∑ i, price x i ≤ U) (m : κ → ℕ)
    (hm : ∀ (i : κ) (t : BTree Q), IsSpokeTree rows L t (q i) (c i) R → t.labels.Nodup →
      q i ∉ t.labels → m i ≤ treeCost P price i t) {W : ℕ}
    (hcut : U * W < U * P.card + ∑ i, m i) : W < L.card := by
  have h := priced_spoke_trees hdeg hL hPL hR hgirth q c hspoke U price hprice m hm
  have h2 : U * W < U * L.card := lt_of_lt_of_le hcut h
  exact lt_of_mul_lt_mul_left h2 (Nat.zero_le U)

end QEDVerify.Code22

#print axioms QEDVerify.Code22.isCostMin_lex_iff
#print axioms QEDVerify.Code22.IsCostMin4.proj
#print axioms QEDVerify.Code22.cost4_permute
#print axioms QEDVerify.Code22.exists_isCostMin4_normalized
#print axioms QEDVerify.Code22.exists_isCostMin4_rooted
#print axioms QEDVerify.Code22.partial_improvement
#print axioms QEDVerify.Code22.partial_improvement_le
#print axioms QEDVerify.Code22.prio_le_of_cyclic_replacement
#print axioms QEDVerify.Code22.mirror
#print axioms QEDVerify.Code22.mirror_extension
#print axioms QEDVerify.Code22.mirror_legal
#print axioms QEDVerify.Code22.pair_rule
#print axioms QEDVerify.Code22.exists_spoke_tree
#print axioms QEDVerify.Code22.priced_spoke_trees
#print axioms QEDVerify.Code22.priced_spoke_trees_cut
