/-
Rules of the cover / shortened-kernel searches for code11, code12 and code13
(rule catalogue: `verification/rules/BY_CODE.md`, rule IDs C11-R1 … C11-R23,
C12-R1 … C12-R27, C13-R1 … C13-R25, Lean targets N1 … N23).
The three codes are Lee lifted products over one cyclic
coordinate; the searches are the "slice" method of code8/code9 for mixed words plus a
cover argument for words supported on one array.

This file adds the rules specific to these three codes. The shared rules for code8 and
code9 are proved in `Code08.lean` and the common library.

Everything in this file is proved: no `sorry`, no axioms beyond Lean's three standard ones
(see the `#print axioms` block at the end).  The statements are abstract; each docstring
names the rules it covers and says how its hypotheses correspond to the programs.

namespace QEDVerify.Code11  (also the machinery shared by all three codes)
   1  shortened kernels and the cover theorem      7  unit-column cells: tight cell, reach
      (pure words of all three codes)                 bound (C11-R13, R17, R18)
   2  parity on odd-degree qubits (C11-R4)         8  pairing bound for T-joins
   3  occupied rows, erasure domains                  (C11-R18, C12-R11)
      (C11-R8, C12-R19)                            9  odd unit-column words (C11-R19)
   4  residue-class product cover (C11-R9)        10  odd words: the two root shapes
   5  pair basis, coset enumeration (C11-R10)         (C11-R21, R22)
   6  event merge in steps of g (C11-R12)         11  lifted-product presentation: commutation,
                                                      column degrees ((H5), C11-R4)
namespace QEDVerify.Code12
   1  selector spaces (C12-R20, R21, (H9))         4  group covers (C12-R26)
   2  peeling (C12-R22)                            5  plane rule (C12-R27)
   3  exhaustive enumeration: information sets,    6  mixed search: fibre parity, homogeneous
      redundant blocks, cosets (C12-R23–R25)          floors, set-valued tables, V-root
                                                      interaction bound (C12-R12–R14, R17)
namespace QEDVerify.Code13
   1  Reed–Solomon selector space (C13-R19)        3  coefficient bisection (C13-R25)
   2  local selector spaces (C13-R24)

What is NOT here, and cannot be read off from this file:
* any statement about the C++/Python itself: that the eliminations return kernel bases,
  that the tables, catalogs and designs are built as specified, traversal orders, masks,
  hashes, threads, capacities;
* facts about concrete tables: that the designs of the file `cover44` are covers
  (`covering.py` constructs them, `audit_design.py` checks them), that the selector bank
  `bank31.dat` of code12 has rank 31 (hypothesis (H9); no program checks it), that the
  Reed–Solomon selector space of code13 has dimension `> W` (computed and asserted at run
  time);
* the instantiation of the abstract theorems for the three concrete codes.  The chain
  `pure_excluded_of_cover` ∘ `cover_of_factor` ∘ (`code11_leaf_cover` |
  `Code12.listed_selector_cover_ker`) states exactly which facts about the input and about
  the exhaustive enumerations remain as hypotheses;
* the hypotheses on the input ((H1)–(H4), (H2′), (H7)–(H9) of the catalogue).  (H5) is
  proved for the lifted-product presentation (`lifted_product_comm`).
See `verification/rules/RULES.md`.
-/
import QEDVerify
import QEDVerify.Code08

namespace QEDVerify.Code11

open Finset
open QEDVerify.Code08

/-! ## 1. Shortened kernels and the cover theorem (pure words of all three codes) -/

section Cover

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The shortened kernel `𝒦(D)`: the words of `K` that vanish outside the erasure domain
`D`.  It is a subspace (a "shortened code"). -/
def shortKer (K : Submodule (ZMod 2) (Q → ZMod 2)) (D : Finset Q) :
    Submodule (ZMod 2) (Q → ZMod 2) where
  carrier := {x | x ∈ K ∧ ∀ q, q ∉ D → x q = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨K.add_mem ha hb, fun q hq => ?_⟩
    show a q + b q = 0
    rw [ha' q hq, hb' q hq, add_zero]
  zero_mem' := ⟨K.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨K.smul_mem c hx, fun q hq => ?_⟩
    show c • x q = 0
    rw [hx' q hq, smul_zero]

omit [Fintype Q] [DecidableEq Q] in
theorem mem_shortKer' {K : Submodule (ZMod 2) (Q → ZMod 2)} {D : Finset Q} {x : Q → ZMod 2} :
    x ∈ shortKer K D ↔ x ∈ K ∧ ∀ q, q ∉ D → x q = 0 := Iff.rfl

/-- `𝒦(D) = { x ∈ 𝒦 : supp x ⊆ D }`. -/
theorem mem_shortKer {K : Submodule (ZMod 2) (Q → ZMod 2)} {D : Finset Q} {x : Q → ZMod 2} :
    x ∈ shortKer K D ↔ x ∈ K ∧ supp x ⊆ D := by
  rw [mem_shortKer']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun q hq => ?_⟩
    by_contra hqD
    exact (mem_supp.1 hq) (h2 q hqD)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun q hq => ?_⟩
    by_contra hx
    exact hq (h2 (mem_supp.2 hx))

omit [Fintype Q] [DecidableEq Q] in
theorem shortKer_mono (K : Submodule (ZMod 2) (Q → ZMod 2)) {D D' : Finset Q} (h : D ⊆ D') :
    shortKer K D ≤ shortKer K D' := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_shortKer'.1 hx
  exact mem_shortKer'.2 ⟨h1, fun q hq => h2 q (fun hD => hq (h hD))⟩

/-- **Cover / shortened-kernel exclusion, abstract form (the pure-U part of section 3.3 of
the catalogue; C11-R8–R10, C12-R19–R27, C13-R18–R25).**

`C` is the sector, `P` a shape of words (for instance "supported on U column `j`"), `G` a
set of symmetries of the sector (the translations `τ^k`, when the flag `sy`/`sym` for (H4)
is set), `Doms` a family of erasure domains.
* `hcover`: every nonzero zero-syndrome word of shape `P` and weight `≤ W` has a translate
  inside one of the domains (the family is a cover up to translation);
* `hsearch`: every shortened kernel `𝒦(D)`, `D ∈ Doms`, has been searched exhaustively:
  each of its nonzero words of weight `≤ W` is a stabilizer (the span test reported none
  as a witness).
Then no logical of shape `P` has weight `≤ W`.  Neither minimality nor a tie-break is
used. -/
theorem excluded_of_cover (C : Sector Q) (W : ℕ) (P : (Q → ZMod 2) → Prop)
    (G : Set (Equiv.Perm Q)) (hG : ∀ σ ∈ G, C.IsAut σ) (Doms : Set (Finset Q))
    (hcover : ∀ y, y ∈ C.K → y ≠ 0 → wt y ≤ W → P y →
      ∃ σ ∈ G, ∃ D ∈ Doms, supp (permute σ y) ⊆ D)
    (hsearch : ∀ D ∈ Doms, ∀ z ∈ shortKer C.K D, z ≠ 0 → wt z ≤ W → z ∈ C.S) :
    ∀ y, C.IsLogical y → P y → W < wt y := by
  intro y hy hP
  by_contra hW
  have hW' : wt y ≤ W := not_lt.1 hW
  obtain ⟨σ, hσ, D, hD, hsub⟩ := hcover y hy.1 hy.ne_zero hW' hP
  have hlog : C.IsLogical (permute σ y) := ((hG σ hσ).isLogical_permute y).2 hy
  have hz : permute σ y ∈ shortKer C.K D := mem_shortKer.2 ⟨hlog.1, hsub⟩
  have hwt : wt (permute σ y) ≤ W := by
    rw [wt_permute]
    exact hW'
  exact hlog.2 (hsearch D hD _ hz hlog.ne_zero hwt)

/-- The same when the flag for (H4) is NOT set: the translations still preserve zero
syndrome ((H3)), but not necessarily the stabilizers.  The programs then submit ALL
translates of every tested word (`inspect` `11K:10–18`, `submitpure` `12PU:29–34`,
`submitPure` `13F:53–60`), which is hypothesis `hsearch` here. -/
theorem excluded_of_cover_all_translates (C : Sector Q) (W : ℕ) (P : (Q → ZMod 2) → Prop)
    (G : Set (Equiv.Perm Q)) (hGK : ∀ σ ∈ G, ∀ v, v ∈ C.K → permute σ v ∈ C.K)
    (Doms : Set (Finset Q))
    (hcover : ∀ y, y ∈ C.K → y ≠ 0 → wt y ≤ W → P y →
      ∃ σ ∈ G, ∃ D ∈ Doms, supp (permute σ y) ⊆ D)
    (hsearch : ∀ D ∈ Doms, ∀ z ∈ shortKer C.K D, z ≠ 0 → wt z ≤ W →
      ∀ σ ∈ G, permute σ.symm z ∈ C.S) :
    ∀ y, C.IsLogical y → P y → W < wt y := by
  intro y hy hP
  by_contra hW
  have hW' : wt y ≤ W := not_lt.1 hW
  obtain ⟨σ, hσ, D, hD, hsub⟩ := hcover y hy.1 hy.ne_zero hW' hP
  have hz : permute σ y ∈ shortKer C.K D := mem_shortKer.2 ⟨hGK σ hσ y hy.1, hsub⟩
  have hwt : wt (permute σ y) = wt y := wt_permute σ y
  have hne : permute σ y ≠ 0 := by
    intro h0
    apply hy.ne_zero
    apply eq_zero_of_wt_eq_zero
    rw [← hwt, h0]
    unfold wt
    rw [supp_zero, Finset.card_empty]
  have h := hsearch D hD _ hz hne (by rw [hwt]; exact hW') σ hσ
  rw [permute_symm_permute] at h
  exact hy.2 h

variable {ι : Type*} [DecidableEq ι]

/-- **No pure logical of weight `≤ W` (C11-R7–R10, C12-R6, R19–R27, C13-R18–R25 put
together).**  Setting of the pure-slice lemma `exists_logical_block` of `Code08.lean`:
`K = ker H`, `blk` assigns a slice to every qubit, `s` is one side (the U columns, or the V
rows) and every row of `H` meets at most one slice of `s`.  For every slice `i ∈ s` let
`Doms i` be the erasure domains tested in that slice (for the U columns: the images of the
factor domains, `cover_of_factor`; for the V rows of code11 the single domain "the whole
row", the kernel being enumerated completely).  If the domains cover the single-slice
kernel words of weight `≤ W` up to `G`, and every shortened kernel was exhausted, then no
logical supported on the slices of `s` has weight `≤ W`. -/
theorem pure_excluded_of_cover {κ : Type*} (C : Sector Q) (H : κ → Finset Q)
    (hK : C.K = kerOf H) (blk : Q → ι) (s : Finset ι)
    (hrow : ∀ k, ∀ q ∈ H k, ∀ q' ∈ H k, blk q ∈ s → blk q' ∈ s → blk q = blk q')
    (W : ℕ) (G : Set (Equiv.Perm Q)) (hG : ∀ σ ∈ G, C.IsAut σ)
    (Doms : ι → Set (Finset Q))
    (hcover : ∀ i ∈ s, ∀ y, y ∈ C.K → y ≠ 0 → wt y ≤ W → (∀ q, y q ≠ 0 → blk q = i) →
      ∃ σ ∈ G, ∃ D ∈ Doms i, supp (permute σ y) ⊆ D)
    (hsearch : ∀ i ∈ s, ∀ D ∈ Doms i, ∀ z ∈ shortKer C.K D, z ≠ 0 → wt z ≤ W → z ∈ C.S) :
    ∀ x, C.IsLogical x → (∀ q, x q ≠ 0 → blk q ∈ s) → W < wt x := by
  intro x hx hsupp
  obtain ⟨i, hi, hlog, hwt⟩ := exists_logical_block H hK blk s hrow hx hsupp
  have hP : ∀ q, piece blk x i q ≠ 0 → blk q = i := by
    intro q hq
    by_contra hne
    exact hq (piece_apply_of_ne hne)
  have h := excluded_of_cover C W (fun y => ∀ q, y q ≠ 0 → blk q = i) G hG (Doms i)
    (fun y hy hy0 hyW hPy => hcover i hi y hy hy0 hyW hPy) (hsearch i hi) (piece blk x i) hlog hP
  omega

/-- The same without the flag for (H4): all translates of every tested word are
submitted. -/
theorem pure_excluded_of_cover_all_translates {κ : Type*} (C : Sector Q) (H : κ → Finset Q)
    (hK : C.K = kerOf H) (blk : Q → ι) (s : Finset ι)
    (hrow : ∀ k, ∀ q ∈ H k, ∀ q' ∈ H k, blk q ∈ s → blk q' ∈ s → blk q = blk q')
    (W : ℕ) (G : Set (Equiv.Perm Q)) (hGK : ∀ σ ∈ G, ∀ v, v ∈ C.K → permute σ v ∈ C.K)
    (Doms : ι → Set (Finset Q))
    (hcover : ∀ i ∈ s, ∀ y, y ∈ C.K → y ≠ 0 → wt y ≤ W → (∀ q, y q ≠ 0 → blk q = i) →
      ∃ σ ∈ G, ∃ D ∈ Doms i, supp (permute σ y) ⊆ D)
    (hsearch : ∀ i ∈ s, ∀ D ∈ Doms i, ∀ z ∈ shortKer C.K D, z ≠ 0 → wt z ≤ W →
      ∀ σ ∈ G, permute σ.symm z ∈ C.S) :
    ∀ x, C.IsLogical x → (∀ q, x q ≠ 0 → blk q ∈ s) → W < wt x := by
  intro x hx hsupp
  obtain ⟨i, hi, hlog, hwt⟩ := exists_logical_block H hK blk s hrow hx hsupp
  have hP : ∀ q, piece blk x i q ≠ 0 → blk q = i := by
    intro q hq
    by_contra hne
    exact hq (piece_apply_of_ne hne)
  have h := excluded_of_cover_all_translates C W (fun y => ∀ q, y q ≠ 0 → blk q = i) G hGK
    (Doms i) (fun y hy hy0 hyW hPy => hcover i hi y hy hy0 hyW hPy) (hsearch i hi)
    (piece blk x i) hlog hP
  omega

/-- **From the factor to a column.**  `L` is the set of local coordinates of one U-slice
(`(i, t)`, `a·M` of them), `e : L → Q` the injective map that places them in column `j`,
`KU` the factor kernel `𝒦 = ker H_U`.  `hfac` says that a zero-syndrome word supported on
the column is a factor-kernel word in local coordinates (the cell rows do not depend on
`j`).  `lift τ` is the action on qubits of a local translation `τ`.  If the local domains
`DomsL` cover the factor kernel up to the local translations (`hcovL`), then their images
cover the kernel words of the column: this is hypothesis `hcover` of
`pure_excluded_of_cover` with `Doms j = { e '' D : D ∈ DomsL }`, i.e. "every tested factor
word is submitted in every column". -/
theorem cover_of_factor {L : Type*} [Fintype L] [DecidableEq L] (e : L → Q)
    (K : Submodule (ZMod 2) (Q → ZMod 2)) (KU : Submodule (ZMod 2) (L → ZMod 2))
    (hfac : ∀ y, y ∈ K → (∀ q, y q ≠ 0 → ∃ c, e c = q) → (fun c => y (e c)) ∈ KU)
    (GLoc : Set (Equiv.Perm L)) (lift : Equiv.Perm L → Equiv.Perm Q)
    (hlift : ∀ τ ∈ GLoc, ∀ c, lift τ (e c) = e (τ c)) (he : Function.Injective e)
    (W : ℕ) (DomsL : Set (Finset L))
    (hcovL : ∀ u, u ∈ KU → u ≠ 0 → wt u ≤ W →
      ∃ τ ∈ GLoc, ∃ D ∈ DomsL, supp (permute τ u) ⊆ D) :
    ∀ y, y ∈ K → y ≠ 0 → wt y ≤ W → (∀ q, y q ≠ 0 → ∃ c, e c = q) →
      ∃ τ ∈ GLoc, ∃ D ∈ DomsL, supp (permute (lift τ) y) ⊆ D.image e := by
  intro y hy hy0 hyW hsupp
  have hu0 : (fun c => y (e c)) ≠ 0 := by
    intro h0
    apply hy0
    funext q
    by_contra hq
    obtain ⟨c, hc⟩ := hsupp q hq
    have h1 := congrFun h0 c
    rw [← hc] at hq
    exact hq h1
  have huW : wt (fun c => y (e c)) ≤ W := by
    refine le_trans ?_ hyW
    unfold wt
    apply Finset.card_le_card_of_injOn e
    · intro c hc
      have h0 : c ∈ supp (fun c => y (e c)) := Finset.mem_coe.1 hc
      have h1 := mem_supp.1 h0
      exact Finset.mem_coe.2 (mem_supp.2 h1)
    · intro c _ c' _ h
      exact he h
  obtain ⟨τ, hτ, D, hD, hsub⟩ := hcovL _ (hfac y hy hsupp) hu0 huW
  refine ⟨τ, hτ, D, hD, ?_⟩
  intro q hq
  have hq0 : permute (lift τ) y q ≠ 0 := mem_supp.1 hq
  have hq' : y ((lift τ).symm q) ≠ 0 := hq0
  obtain ⟨c, hc⟩ := hsupp _ hq'
  have hqc : q = e (τ c) := by
    rw [← hlift τ hτ c, hc, Equiv.apply_symm_apply]
  have hmem : τ c ∈ supp (permute τ (fun c => y (e c))) := by
    rw [mem_supp, permute_apply, hc]
    exact hq'
  rw [hqc]
  exact Finset.mem_image_of_mem e (hsub hmem)

end Cover

/-! ## 2. Parity on the odd-degree qubits (C11-R4 = N9, C12-R13 = N17) -/

section Parity

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Parity on the set of odd-degree qubits.**  Let `row t`, `t : V`, be a family of
checks and `F` the set of qubits that lie in an odd number of them.  Every word with zero
syndrome on the family has an even number of qubits in `F`.
(Sum the checks: `Σ_t |row t ∩ x| = Σ_{q ∈ x} deg q ≡ |x ∩ F|`.) -/
theorem even_card_inter_of_degree_parity {V : Type*} [Fintype V] (row : V → Finset Q)
    (F : Finset Q)
    (hdeg : ∀ q, ((Finset.univ.filter fun t => q ∈ row t).card : ZMod 2) =
      if q ∈ F then 1 else 0)
    (x : Q → ZMod 2) (hx : ∀ t, parityOn (row t) x = 0) : Even (supp x ∩ F).card := by
  have h1 : ∑ t, parityOn (row t) x = 0 := Finset.sum_eq_zero (fun t _ => hx t)
  rw [sum_parityOn_rows] at h1
  have h2 : ∀ q, x q * ((Finset.univ.filter fun t => q ∈ row t).card : ZMod 2)
      = indicator (supp x ∩ F) q := by
    intro q
    rw [hdeg q]
    unfold indicator
    by_cases hF : q ∈ F
    · rcases zmod2_cases (x q) with h0 | h1
      · have hn : q ∉ supp x ∩ F := fun h => (mem_supp.1 (Finset.mem_inter.1 h).1) h0
        rw [ite_eq_left hF, ite_eq_right hn, h0, zero_mul]
      · have hm : q ∈ supp x ∩ F :=
          Finset.mem_inter.2 ⟨mem_supp.2 (by rw [h1]; decide), hF⟩
        rw [ite_eq_left hF, ite_eq_left hm, h1, mul_one]
    · have hn : q ∉ supp x ∩ F := fun h => hF (Finset.mem_inter.1 h).2
      rw [ite_eq_right hF, ite_eq_right hn, mul_zero]
  rw [Finset.sum_congr rfl (fun q _ => h2 q), sum_indicator] at h1
  exact ZMod.natCast_eq_zero_iff_even.1 h1

/-- **Even weight (C11-R4, N9).**  If every qubit lies in an odd number of the checks
`row t`, every word with zero syndrome has even weight.  For code11 the hypothesis is:
every U qubit lies in 5 checks and every V qubit in 9 (single offsets, (H2′)), which
follows from the set equality asserted at `11G:29`; no program counts the degrees. -/
theorem even_wt_of_odd_degrees {V : Type*} [Fintype V] (row : V → Finset Q)
    (hdeg : ∀ q, Odd (Finset.univ.filter fun t => q ∈ row t).card)
    {x : Q → ZMod 2} (hx : x ∈ kerOf row) : Even (wt x) := by
  have h := even_card_inter_of_degree_parity row Finset.univ
    (fun q => by
      rw [ite_eq_left (Finset.mem_univ q)]
      exact ZMod.natCast_eq_one_iff_odd.2 (hdeg q)) x (mem_kerOf.1 hx)
  rw [Finset.inter_univ] at h
  exact h

/-- **Rounding the cutoff (C11-R4; `11CS:11–12`, and the claim "44 excluded ⟹ d ≥ 46").**
With all column degrees odd, an exclusion at an even `W` holds at `W + 1`. -/
theorem excluded_succ_of_odd_degrees {V : Type*} [Fintype V] {C : Sector Q}
    (row : V → Finset Q) (hK : C.K = kerOf row)
    (hdeg : ∀ q, Odd (Finset.univ.filter fun t => q ∈ row t).card)
    {W : ℕ} (hW : Even W) (hex : C.Excluded W) : C.Excluded (W + 1) := by
  intro v hv
  have h1 := hex v hv
  have h2 : Even (wt v) := even_wt_of_odd_degrees row hdeg (by rw [← hK]; exact hv.1)
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

/-- The parity of a word on a set of qubits is the parity of the number of its qubits in
the set. -/
theorem parityOn_eq_card (s : Finset Q) (y : Q → ZMod 2) :
    parityOn s y = ((supp y ∩ s).card : ZMod 2) := by
  unfold parityOn
  have h : ∀ q ∈ s, y q = if q ∈ supp y then 1 else 0 := by
    intro q _
    by_cases hq : q ∈ supp y
    · rw [ite_eq_left hq]
      exact zmod2_ne_zero.1 (mem_supp.1 hq)
    · rw [ite_eq_right hq]
      by_contra h
      exact hq (mem_supp.2 h)
  have h2 : (s.filter fun q => q ∈ supp y) = supp y ∩ s := by
    ext q
    rw [Finset.mem_filter, Finset.mem_inter]
    exact and_comm
  rw [Finset.sum_congr rfl h, Finset.sum_boole, h2]

end Parity

section Refinement

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Refinement of a domain (the recursion of C12-R26, C13-R24 and of the deferred
domains of C12-R27).**  If every word of weight `≤ W` of the shortened kernel `𝒦(D)` lies
in one of the sub-domains `D' ∈ Sub` (a cover of `𝒦(D)`: `Code12.group_cover`,
`Code13.group_selector`, `Code12.plane_rule`), and every `𝒦(D')` has been exhausted, then
`𝒦(D)` has been exhausted. -/
theorem searched_of_refinement (K S : Submodule (ZMod 2) (Q → ZMod 2)) (W : ℕ)
    (D : Finset Q) (Sub : Set (Finset Q))
    (href : ∀ z ∈ shortKer K D, z ≠ 0 → wt z ≤ W → ∃ D' ∈ Sub, supp z ⊆ D')
    (hsub : ∀ D' ∈ Sub, ∀ z ∈ shortKer K D', z ≠ 0 → wt z ≤ W → z ∈ S) :
    ∀ z ∈ shortKer K D, z ≠ 0 → wt z ≤ W → z ∈ S := by
  intro z hz hz0 hzW
  obtain ⟨D', hD', hsupp⟩ := href z hz hz0 hzW
  exact hsub D' hD' z (mem_shortKer.2 ⟨(mem_shortKer.1 hz).1, hsupp⟩) hz0 hzW

omit [Fintype Q] in
/-- **Row sets: inclusion plus count gives equality (C11-R3, C12-R3 "runtime checks").**
The decisive commands assert only `hz ⊆ T(hx)` (`11G:31`, `XG:27`); equality — the
hypothesis of the sector exchange `excluded_exchange` of `Code08.lean` — follows if `hz`
has at least as many distinct rows as `hx`.  No decisive program asserts that count. -/
theorem rows_eq_of_subset_of_card (hz hx : Finset (Finset Q)) (T : Finset Q → Finset Q)
    (hsub : hz ⊆ hx.image T) (hcard : hx.card ≤ hz.card) : hz = hx.image T :=
  Finset.eq_of_subset_of_card_le hsub (le_trans Finset.card_image_le hcard)

end Refinement

/-! ## 3. Occupied rows and erasure domains (C11-R8, C12-R19, C13-R18 = N1; N3)

`Cd` is the set of coordinates of the pure-U factor (local qubits `(i, t)` of one U-slice),
`R` a family of check rows of the factor — one check class of code11 (`R` = the times of
class 0) or one check row `r` of code12/13 (`R` = the times of row `r`) — and
`inc c ⊆ R` the rows of the family that contain coordinate `c`.
-/

section Occupied

variable {Cd R : Type*} [DecidableEq Cd] [DecidableEq R]

/-- The occupied rows `O(x)` of a set `x` of coordinates: the rows of the family that
contain a coordinate of `x`. -/
def occ (inc : Cd → Finset R) (x : Finset Cd) : Finset R := x.biUnion inc

omit [DecidableEq Cd] in
theorem mem_occ {inc : Cd → Finset R} {x : Finset Cd} {ρ : R} :
    ρ ∈ occ inc x ↔ ∃ c ∈ x, ρ ∈ inc c := Finset.mem_biUnion

omit [DecidableEq Cd] in
/-- **Occupied-row bound (C11-R8 general form, C12-R19; N1).**  Let every coordinate of `x`
lie in at most two rows of the family and let every row contain an even number of
coordinates of `x`.  With `m` the number of coordinates of `x` in at most one row,
`2·|O(x)| + m ≤ 2·|x|`.  (Count incidences: at most `2|x| - m`, at least 2 per occupied
row.) -/
theorem occupied_rows_bound (inc : Cd → Finset R) (x : Finset Cd)
    (h2 : ∀ c ∈ x, (inc c).card ≤ 2)
    (heven : ∀ ρ, Even (x.filter fun c => ρ ∈ inc c).card) :
    2 * (occ inc x).card + (x.filter fun c => (inc c).card ≤ 1).card ≤ 2 * x.card := by
  have hcount : ∑ ρ ∈ occ inc x, (x.filter fun c => ρ ∈ inc c).card
      = ∑ c ∈ x, (inc c).card := by
    have h1 : ∀ c ∈ x, (inc c).card = ∑ ρ ∈ occ inc x, if ρ ∈ inc c then 1 else 0 := by
      intro c hc
      rw [← Finset.card_filter]
      congr 1
      ext ρ
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨mem_occ.2 ⟨c, hc, h⟩, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [Finset.card_filter]
  have hlow : ∑ _ρ ∈ occ inc x, 2 ≤ ∑ ρ ∈ occ inc x, (x.filter fun c => ρ ∈ inc c).card := by
    apply Finset.sum_le_sum
    intro ρ hρ
    obtain ⟨c, hc, hρc⟩ := mem_occ.1 hρ
    have hpos : 0 < (x.filter fun c => ρ ∈ inc c).card :=
      Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, hρc⟩⟩
    obtain ⟨k, hk⟩ := heven ρ
    omega
  rw [Finset.sum_const, smul_eq_mul] at hlow
  have hup : ∑ c ∈ x, ((inc c).card + if (inc c).card ≤ 1 then 1 else 0) ≤ ∑ _c ∈ x, 2 := by
    apply Finset.sum_le_sum
    intro c hc
    have := h2 c hc
    split_ifs <;> omega
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.card_filter] at hup
  omega

/-- `Dom(E)`: the coordinates incident to no row of `E` (`restrict_to` `12PU:12–15`,
`restrictRow` `13F:19–23`). -/
def dom [Fintype Cd] (inc : Cd → Finset R) (E : Finset R) : Finset Cd :=
  Finset.univ.filter fun c => Disjoint (inc c) E

/-- `Coord(T)` (the complementary form used by code11): the coordinates all of whose rows
lie in `T`. -/
def coordsIn [Fintype Cd] (inc : Cd → Finset R) (T : Finset R) : Finset Cd :=
  Finset.univ.filter fun c => inc c ⊆ T

omit [DecidableEq Cd] in
/-- **Erasure domain (N3, first half).**  A set of coordinates none of whose rows lies in
`E` is contained in `Dom(E)`. -/
theorem subset_dom [Fintype Cd] {inc : Cd → Finset R} {x : Finset Cd} {E : Finset R}
    (h : Disjoint (occ inc x) E) : x ⊆ dom inc E := by
  intro c hc
  refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
  exact Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem inc hc) h

omit [DecidableEq Cd] in
/-- **Second claim of C11-R8.**  `x ⊆ Coord(T)` for every `T ⊇ O(x)`. -/
theorem subset_coordsIn [Fintype Cd] {inc : Cd → Finset R} {x : Finset Cd} {T : Finset R}
    (h : occ inc x ⊆ T) : x ⊆ coordsIn inc T := by
  intro c hc
  refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
  exact (Finset.subset_biUnion_of_mem inc hc).trans h

/-- N1 for a word of the factor kernel: `hker` is "zero syndrome on every row of the
family" (the row `ρ` is the set of coordinates `c` with `ρ ∈ inc c`). -/
theorem occupied_rows_bound_ker [Fintype Cd] (inc : Cd → Finset R) (y : Cd → ZMod 2)
    (h2 : ∀ c, y c ≠ 0 → (inc c).card ≤ 2)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0) :
    2 * (occ inc (supp y)).card + ((supp y).filter fun c => (inc c).card ≤ 1).card
      ≤ 2 * wt y := by
  refine occupied_rows_bound inc (supp y) (fun c hc => h2 c (mem_supp.1 hc)) (fun ρ => ?_)
  have h := hker ρ
  rw [parityOn_eq_card] at h
  have h3 : supp y ∩ (Finset.univ.filter fun c => ρ ∈ inc c)
      = (supp y).filter fun c => ρ ∈ inc c := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h3] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

/-- **Use in code11 (C11-R8; `11K:93–96`, `K==W/2`).**  If every coordinate lies in at
most one row of the family (check class 0: exactly one, by (H2′)), a kernel word of weight
`≤ W` occupies at most `⌊W/2⌋` rows. -/
theorem occ_card_le_half [Fintype Cd] (inc : Cd → Finset R) (y : Cd → ZMod 2)
    (h1 : ∀ c, y c ≠ 0 → (inc c).card ≤ 1)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0)
    {W : ℕ} (hW : wt y ≤ W) : (occ inc (supp y)).card ≤ W / 2 := by
  have h := occupied_rows_bound_ker inc y (fun c hc => le_trans (h1 c hc) (by omega)) hker
  have hf : ((supp y).filter fun c => (inc c).card ≤ 1) = supp y :=
    Finset.filter_true_of_mem (fun c hc => h1 c (mem_supp.1 hc))
  rw [hf] at h
  have hw : (supp y).card = wt y := rfl
  omega

/-- **Use in code12/13 (C12-R19 plain bound, C13-R18).**  With column weight `≤ 2` in the
row (`XC:79–80`), a kernel word occupies at most as many times as it has coordinates. -/
theorem occ_card_le_wt [Fintype Cd] (inc : Cd → Finset R) (y : Cd → ZMod 2)
    (h2 : ∀ c, y c ≠ 0 → (inc c).card ≤ 2)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0) :
    (occ inc (supp y)).card ≤ wt y := by
  have h := occupied_rows_bound_ker inc y h2 hker
  omega

end Occupied

/-! ## 4. The residue-class product cover of code11 (C11-R9 = N6)

`Tm` is the set of times of check class 0 (`Z_45`), `τ` the translation by one.  The times
split into `g = 5` classes (`cls t = t mod 5`), and inside a class a time has a position
`pos t ∈ Z_n`, `n = 9` (`t = 5·pos + cls`).  Translation by one moves class `cl` to
`cl + 1`; translation by `g` fixes every class and adds one to every position.
-/

section ProductCover

variable {g n : ℕ}

/-- A plain design `𝔇(k, a, 0)`: every `k`-subset of `Z_n` lies in a member.  (The block
size `a` plays no role for the cover property.) -/
def PlainCover (Dsg : Finset (Finset (ZMod n))) (k : ℕ) : Prop :=
  ∀ S : Finset (ZMod n), S.card = k → ∃ B ∈ Dsg, S ⊆ B

/-- A cyclic design `𝔇(k, a, 1)`: every `k`-subset of `Z_n` has a rotation inside a
member. -/
def CyclicCover (Dsg : Finset (Finset (ZMod n))) (k : ℕ) : Prop :=
  ∀ S : Finset (ZMod n), S.card = k → ∃ B ∈ Dsg, ∃ j : ZMod n, S.image (fun i => i + j) ⊆ B

/-- A plan: one design per class and at most one anchor class (`cyc = 1`). -/
structure Plan (g n : ℕ) where
  design : ZMod g → Finset (Finset (ZMod n))
  anchor : Option (ZMod g)

/-- The plan serves the count tuple `c`: the design of every class covers the subsets of
the size prescribed by `c`, plainly, or cyclically for the anchor class. -/
def Plan.Valid (P : Plan g n) (c : ZMod g → ℕ) : Prop :=
  (∀ cl, P.anchor ≠ some cl → PlainCover (P.design cl) (c cl)) ∧
    ∀ cl, P.anchor = some cl → CyclicCover (P.design cl) (c cl)

variable {Tm : Type*}

/-- A leaf of a plan: `T = ⋃_cl { t : cls t = cl, pos t ∈ B_cl }` with `B_cl` a member of
the design of class `cl`. -/
def Plan.IsLeaf (P : Plan g n) (cls : Tm → ZMod g) (pos : Tm → ZMod n) (T : Finset Tm) :
    Prop :=
  ∃ B : ZMod g → Finset (ZMod n), (∀ cl, B cl ∈ P.design cl) ∧ ∀ t, t ∈ T ↔ pos t ∈ B (cls t)

theorem cls_pow (τ : Equiv.Perm Tm) (cls : Tm → ZMod g) (hcls : ∀ t, cls (τ t) = cls t + 1)
    (m : ℕ) (t : Tm) : cls ((τ ^ m) t) = cls t + m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hcls, ih, Nat.cast_succ, add_assoc]

theorem pos_pow_mul (τ : Equiv.Perm Tm) (pos : Tm → ZMod n)
    (hpos : ∀ t, pos ((τ ^ g) t) = pos t + 1) (j : ℕ) (t : Tm) :
    pos ((τ ^ (g * j)) t) = pos t + j := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, ih, hpos, Nat.cast_succ]
    ring

/-- **Residue-class product cover (C11-R9, N6).**  Hypotheses:
* `hcls`, `hpos`, `hinj`: the class/position structure of the times described above
  (`zmod_classes` below gives it for `Z_{g·n}`);
* `hplans`: for every count tuple `c` with `Σ c = K` some rotation of `c` has a valid plan
  (`plans_of_rotation_least`: it is enough to have one for every rotation-least tuple, as
  `covering.py` produces and `audit_design.py` checks, `11A:35–36`);
* `K ≤ |Tm|` (22 ≤ 45).
Conclusion: every set `O` of at most `K` times has a translate `τ^k O` inside a leaf of
one of the plans.  The designs are used only through their cover property; that the
tables in the file `cover44` have it is a computed fact (the greedy loop of `11D:14–33`
ends only when nothing is uncovered; `audit_design.py` re-checks it by brute force). -/
theorem product_cover [Fintype Tm] [DecidableEq Tm] [NeZero g] [NeZero n]
    (τ : Equiv.Perm Tm) (cls : Tm → ZMod g) (pos : Tm → ZMod n)
    (hcls : ∀ t, cls (τ t) = cls t + 1) (hpos : ∀ t, pos ((τ ^ g) t) = pos t + 1)
    (hinj : ∀ t t', cls t = cls t' → pos t = pos t' → t = t')
    (K : ℕ) (hK : K ≤ Fintype.card Tm) (plans : Set (Plan g n))
    (hplans : ∀ c : ZMod g → ℕ, ∑ cl, c cl = K →
      ∃ s : ZMod g, ∃ P ∈ plans, P.Valid (fun cl => c (cl - s)))
    (O : Finset Tm) (hO : O.card ≤ K) :
    ∃ k : ℕ, ∃ P ∈ plans, ∃ T : Finset Tm, P.IsLeaf cls pos T ∧ O.image (τ ^ k) ⊆ T := by
  obtain ⟨O', hOO', hO'⟩ := Finset.exists_superset_card_eq hO hK
  have hsum : ∑ cl, (O'.filter fun t => cls t = cl).card = K := by
    rw [← hO']
    exact (Finset.card_eq_sum_card_fiberwise (f := cls) (s := O') (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
  obtain ⟨s, P, hP, hval⟩ := hplans (fun cl => (O'.filter fun t => cls t = cl).card) hsum
  -- the pattern of the translate by `s` in class `cl`
  obtain ⟨S, hS⟩ : ∃ S : ZMod g → Finset (ZMod n), ∀ cl,
      S cl = (O'.filter fun t => cls t = cl - s).image fun t => pos ((τ ^ s.val) t) :=
    ⟨_, fun _ => rfl⟩
  have hclss : ∀ t, cls ((τ ^ s.val) t) = cls t + s := by
    intro t
    rw [cls_pow τ cls hcls, ZMod.natCast_zmod_val]
  have hScard : ∀ cl, (S cl).card = (O'.filter fun t => cls t = cl - s).card := by
    intro cl
    rw [hS cl]
    apply Finset.card_image_of_injOn
    intro t ht t' ht' h
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).2
    have h3 : cls ((τ ^ s.val) t) = cls ((τ ^ s.val) t') := by
      rw [hclss, hclss, h1, h2]
    exact (τ ^ s.val).injective (hinj _ _ h3 h)
  have key : ∃ j₀ : ZMod n, ∀ cl, ∃ B ∈ P.design cl, (S cl).image (fun i => i + j₀) ⊆ B := by
    by_cases hex : ∃ a, P.anchor = some a
    · obtain ⟨a, ha⟩ := hex
      obtain ⟨Ba, hBa, j₀, hj₀⟩ := hval.2 a ha (S a) (hScard a)
      refine ⟨j₀, fun cl => ?_⟩
      by_cases hcl : cl = a
      · rw [hcl]
        exact ⟨Ba, hBa, hj₀⟩
      · have hne : P.anchor ≠ some cl := by
          rw [ha]
          intro h
          exact hcl (Option.some.inj h).symm
        exact hval.1 cl hne ((S cl).image fun i => i + j₀)
          (by rw [Finset.card_image_of_injective _ (add_left_injective j₀)]; exact hScard cl)
    · refine ⟨0, fun cl => ?_⟩
      have hne : P.anchor ≠ some cl := fun h => hex ⟨cl, h⟩
      exact hval.1 cl hne ((S cl).image fun i => i + 0)
        (by rw [Finset.card_image_of_injective _ (add_left_injective 0)]; exact hScard cl)
  obtain ⟨j₀, hB⟩ := key
  choose B hBd hBsub using hB
  refine ⟨g * j₀.val + s.val, P, hP, Finset.univ.filter (fun t => pos t ∈ B (cls t)),
    ⟨B, hBd, fun t => ?_⟩, ?_⟩
  · rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ t, h⟩⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (τ ^ (g * j₀.val + s.val)) t = (τ ^ (g * j₀.val)) ((τ ^ s.val) t) := by
      rw [pow_add, Equiv.Perm.mul_apply]
    have h2 : cls ((τ ^ (g * j₀.val + s.val)) t) = cls t + s := by
      rw [h1, cls_pow τ cls hcls, hclss, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    have h3 : pos ((τ ^ (g * j₀.val + s.val)) t) = pos ((τ ^ s.val) t) + j₀ := by
      rw [h1, pos_pow_mul τ pos hpos, ZMod.natCast_zmod_val]
    rw [h2, h3]
    apply hBsub
    refine Finset.mem_image.2 ⟨pos ((τ ^ s.val) t), ?_, rfl⟩
    rw [hS]
    refine Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨hOO' ht, ?_⟩, rfl⟩
    rw [add_sub_cancel_right]

/-- Every count tuple has a rotation that is least among its rotations, for any linear
order `key` on tuples (the program uses the lexicographic order, `11D:40–54`). -/
theorem exists_rotation_least [NeZero g] {α : Type*} [LinearOrder α]
    (key : (ZMod g → ℕ) → α) (c : ZMod g → ℕ) :
    ∃ s : ZMod g, ∀ s' : ZMod g,
      key (fun cl => c (cl - s)) ≤ key (fun cl => c (cl - s' - s)) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod g))
    (fun s => key (fun cl => c (cl - s))) Finset.univ_nonempty
  refine ⟨s, fun s' => ?_⟩
  have h : key (fun cl => c (cl - s)) ≤ key (fun cl => c (cl - (s' + s))) :=
    hs (s' + s) (Finset.mem_univ _)
  have h2 : (fun cl => c (cl - (s' + s))) = fun cl => c (cl - s' - s) := by
    funext cl
    rw [sub_add_eq_sub_sub]
  rw [h2] at h
  exact h

/-- **The plans are complete (C11-R9).**  A file that holds a valid plan for every tuple
of total `K` that is least among its rotations satisfies hypothesis `hplans` of
`product_cover`. -/
theorem plans_of_rotation_least [NeZero g] {α : Type*} [LinearOrder α]
    (key : (ZMod g → ℕ) → α) (K : ℕ) (plans : Set (Plan g n))
    (h : ∀ c : ZMod g → ℕ, ∑ cl, c cl = K →
      (∀ s' : ZMod g, key c ≤ key (fun cl => c (cl - s'))) → ∃ P ∈ plans, P.Valid c) :
    ∀ c : ZMod g → ℕ, ∑ cl, c cl = K →
      ∃ s : ZMod g, ∃ P ∈ plans, P.Valid (fun cl => c (cl - s)) := by
  intro c hc
  obtain ⟨s, hs⟩ := exists_rotation_least key c
  refine ⟨s, h (fun cl => c (cl - s)) ?_ hs⟩
  rw [← hc]
  exact Equiv.sum_comp (Equiv.subRight s) c

/-- **The class/position structure of `Z_{g·n}`** (C11-R9: "translation by 1 maps `G_cl`
onto `G_{cl+1}`; translation by `g` fixes every class and adds 1 to every pattern").
`cls t = t mod g`, `pos t = ⌊t / g⌋ mod n`, `τ = (· + 1)`. -/
theorem zmod_classes (g n : ℕ) [NeZero g] [NeZero n] :
    (∀ t : ZMod (g * n), ((t + 1).val : ZMod g) = (t.val : ZMod g) + 1) ∧
    (∀ t : ZMod (g * n), (((t + (g : ZMod (g * n))).val / g : ℕ) : ZMod n)
        = ((t.val / g : ℕ) : ZMod n) + 1) ∧
    (∀ t t' : ZMod (g * n), ((t.val : ℕ) : ZMod g) = (t'.val : ZMod g) →
        ((t.val / g : ℕ) : ZMod n) = ((t'.val / g : ℕ) : ZMod n) → t = t') := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨fun t => ?_, fun t => ?_, fun t t' h1 h2 => ?_⟩
  · have h : ((t + 1).val : ZMod g) = ((t.val + 1 : ℕ) : ZMod g) := by
      rw [ZMod.natCast_eq_natCast_iff', ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right g n)]
      have h1 : (1 : ZMod (g * n)).val % g = 1 % g := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right g n)]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    rw [h, Nat.cast_add, Nat.cast_one]
  · have h : (t + (g : ZMod (g * n))).val / g = (t.val / g + 1) % n := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_mul_right_div_self,
        Nat.add_div_right _ hg]
    rw [h, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  · have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
    have ht : t.val / g < n := Nat.div_lt_of_lt_mul (ZMod.val_lt t)
    have ht' : t'.val / g < n := Nat.div_lt_of_lt_mul (ZMod.val_lt t')
    rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h4
    apply ZMod.val_injective
    rw [← Nat.div_add_mod t.val g, ← Nat.div_add_mod t'.val g, h3, h4]

end ProductCover

/-! ### The cover of the factor kernel of code11 (C11-R8 + C11-R9 put together) -/

section Code11Chain

variable {Cd Tm : Type*} [Fintype Cd] [DecidableEq Cd] [Fintype Tm] [DecidableEq Tm]

omit [Fintype Cd] [DecidableEq Cd] [Fintype Tm] in
/-- If the translation `σ` of the coordinates and the translation `τ` of the times are
compatible with the incidence (the factor matrix `H_U` is circulant), so are their
powers. -/
theorem inc_pow (inc : Cd → Finset Tm) (σ : Equiv.Perm Cd) (τ : Equiv.Perm Tm)
    (hinc : ∀ c, inc (σ c) = (inc c).image τ) (k : ℕ) (c : Cd) :
    inc ((σ ^ k) c) = (inc c).image (τ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (σ ^ (k + 1)) c = σ ((σ ^ k) c) := by rw [pow_succ', Equiv.Perm.mul_apply]
    have h2 : ∀ t, (τ ^ (k + 1)) t = τ ((τ ^ k) t) := by
      intro t
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h1, hinc, ih, Finset.image_image]
    apply Finset.image_congr
    intro t _
    exact (h2 t).symm

/-- **Leaf cover of the factor kernel (C11-R8 with C11-R9).**  `inc c` = the times of
check class 0 that contain coordinate `c` (exactly one, by (H2′)); `σ`, `τ` the
translations of coordinates and times.  Every factor-kernel word `y` of weight `≤ W`, with
`⌊W/2⌋ ≤ K`, has a translate inside `Coord(T)` for a leaf `T` of one of the plans.  This
is hypothesis `hcovL` of `cover_of_factor` with the local domains `Coord(T)`, `T` a leaf;
`coverpure` enumerates `𝒦(Coord(T))` for every leaf (C11-R10). -/
theorem code11_leaf_cover {g n : ℕ} [NeZero g] [NeZero n] (inc : Cd → Finset Tm)
    (σ : Equiv.Perm Cd) (τ : Equiv.Perm Tm) (hinc : ∀ c, inc (σ c) = (inc c).image τ)
    (cls : Tm → ZMod g) (pos : Tm → ZMod n) (hcls : ∀ t, cls (τ t) = cls t + 1)
    (hpos : ∀ t, pos ((τ ^ g) t) = pos t + 1)
    (hinj : ∀ t t', cls t = cls t' → pos t = pos t' → t = t')
    (K : ℕ) (hK : K ≤ Fintype.card Tm) (plans : Set (Plan g n))
    (hplans : ∀ c : ZMod g → ℕ, ∑ cl, c cl = K →
      ∃ s : ZMod g, ∃ P ∈ plans, P.Valid (fun cl => c (cl - s)))
    (y : Cd → ZMod 2) (h1 : ∀ c, y c ≠ 0 → (inc c).card ≤ 1)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0)
    {W : ℕ} (hW : wt y ≤ W) (hKW : W / 2 ≤ K) :
    ∃ k : ℕ, ∃ P ∈ plans, ∃ T : Finset Tm, P.IsLeaf cls pos T ∧
      supp (permute (σ ^ k) y) ⊆ coordsIn inc T := by
  have hO := occ_card_le_half inc y h1 hker hW
  obtain ⟨k, P, hP, T, hleaf, hsub⟩ := product_cover τ cls pos hcls hpos hinj K hK plans
    hplans (occ inc (supp y)) (le_trans hO hKW)
  refine ⟨k, P, hP, T, hleaf, ?_⟩
  rw [supp_permute, Finset.map_eq_image]
  intro q hq
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have h2 : inc ((σ ^ k) c) = (inc c).image (τ ^ k) := inc_pow inc σ τ hinc k c
  show inc ((σ ^ k) c) ⊆ T
  rw [h2]
  exact (Finset.image_subset_image (Finset.subset_biUnion_of_mem inc hc)).trans hsub

end Code11Chain

/-! ## 5. Pair basis and coset enumeration of a leaf kernel (C11-R10 = N7, N8) -/

section PairBasis

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The pair `p(f) = {f, last}` as a vector (`masks0`, `11K:93–95`: `f < 8`, `last = 8`,
the nine coordinates of one time of check class 0). -/
def pairVec (last f : F) : F → ZMod 2 := indicator ({f, last} : Finset F)

omit [Fintype F] in
theorem pairVec_apply (last f q : F) :
    pairVec last f q = if q = f ∨ q = last then 1 else 0 := by
  unfold pairVec indicator
  simp only [Finset.mem_insert, Finset.mem_singleton]

theorem pairSum_apply_ne (last : F) (c : F → ZMod 2) {q : F} (hq : q ≠ last) :
    (∑ f ∈ Finset.univ.erase last, c f • pairVec last f) q = c q := by
  rw [Finset.sum_apply,
    Finset.sum_eq_single_of_mem q (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩)]
  · show c q • pairVec last q q = c q
    rw [pairVec_apply, ite_eq_left (Or.inl rfl), smul_eq_mul, mul_one]
  · intro f _ hfq
    show c f • pairVec last f q = 0
    have hn : ¬ (q = f ∨ q = last) := by
      rintro (h | h)
      · exact hfq h.symm
      · exact hq h
    rw [pairVec_apply, ite_eq_right hn, smul_zero]

theorem pairSum_apply_last (last : F) (c : F → ZMod 2) :
    (∑ f ∈ Finset.univ.erase last, c f • pairVec last f) last
      = ∑ f ∈ Finset.univ.erase last, c f := by
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro f _
  show c f • pairVec last f last = c f
  rw [pairVec_apply, ite_eq_left (Or.inr rfl), smul_eq_mul, mul_one]

/-- **Pair basis (C11-R10 step 1, N7).**  A vector on a finite set `F` has even weight
(sum zero) iff it is a combination of the pairs `{f, last}`, `f ≠ last`. -/
theorem pair_basis (last : F) (y : F → ZMod 2) :
    (∑ f, y f = 0) ↔
      ∃ c : F → ZMod 2, y = ∑ f ∈ Finset.univ.erase last, c f • pairVec last f := by
  constructor
  · intro h
    refine ⟨y, ?_⟩
    funext q
    by_cases hq : q = last
    · rw [hq, pairSum_apply_last]
      have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ last)
      rw [h] at h1
      exact zmod2_eq_of_add_eq_zero h1
    · rw [pairSum_apply_ne last y hq]
  · rintro ⟨c, rfl⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), pairSum_apply_last,
      Finset.sum_congr rfl (fun q hq => pairSum_apply_ne last c (Finset.mem_erase.1 hq).1)]
    exact zmod2_add_self _

/-- … and the combination is unique: the pairs are a basis ("freely spanned"). -/
theorem pair_basis_unique (last : F) (c c' : F → ZMod 2)
    (h : ∑ f ∈ Finset.univ.erase last, c f • pairVec last f
      = ∑ f ∈ Finset.univ.erase last, c' f • pairVec last f) :
    ∀ f, f ≠ last → c f = c' f := by
  intro f hf
  have h1 := congrFun h f
  rw [pairSum_apply_ne last c hf, pairSum_apply_ne last c' hf] at h1
  exact h1

/-- The same for a family indexed by the times `t ∈ T` of a leaf: a word on
`Coord(T) ≅ T × F` has zero syndrome in check class 0 (even weight on the coordinates of
every time) iff it is a combination of the pairs `p(t, f)`.  The remaining conditions
(classes 1–4) are then linear in the coefficients `c`, which is the system that
`Solver` (`11K:36–91`) eliminates. -/
theorem pair_basis_family {Tt : Type*} (last : F) (y : Tt → F → ZMod 2) :
    (∀ t, ∑ f, y t f = 0) ↔
      ∃ c : Tt → F → ZMod 2,
        ∀ t, y t = ∑ f ∈ Finset.univ.erase last, c t f • pairVec last f := by
  constructor
  · intro h
    choose c hc using fun t => (pair_basis last (y t)).1 (h t)
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩ t
    exact (pair_basis last (y t)).2 ⟨c t, hc t⟩

end PairBasis

/-- **Incremental kernel / coset enumeration (C11-R10 step 2, N8).**  Let `b 0, …,
b (n-1)` be the kernel vectors in the order in which the elimination finds them.  Every
nonzero element of their span is `b j + (a subset sum of the earlier ones)` for some `j`:
it is visited by `submitCoset(b j)` (`11K:50–62`), which walks the whole coset
`b j + span(b 0, …, b (j-1))` at the moment `b j` is found.  (Independence of the `b j` is
not needed for completeness; it only makes the cosets disjoint.) -/
theorem incremental_kernel_complete {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {n : ℕ} (b : Fin n → M) {x : M} (hx : x ∈ Submodule.span (ZMod 2) (Set.range b))
    (hx0 : x ≠ 0) :
    ∃ j : Fin n, ∃ I : Finset (Fin n), (∀ i ∈ I, i < j) ∧ x = b j + ∑ i ∈ I, b i := by
  obtain ⟨I, rfl⟩ := (mem_span_range_iff_subset_sum b x).1 hx
  have hI : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx0
    rw [h, Finset.sum_empty]
  refine ⟨I.max' hI, I.erase (I.max' hI), fun i hi => ?_, ?_⟩
  · exact lt_of_le_of_ne (I.le_max' i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
  · exact (Finset.add_sum_erase I b (I.max'_mem hI)).symm

/-! ## 6. Event merge in steps of `g` (C11-R12 = N11)

Setting of section 1 of `Code08.lean` (`key`, `nextSlice`), with a step `g > 0` (`g = 2`
in code11: all slice weights have the common parity `ρ`, and the floors `l i ≡ ρ`).  The
events of slice `i` are the weights `l i + g·m`, `m = 0, 1, …`; the event `(i, m)` has the
key `(l i + g·m + p i, i)`.  A completion puts weight `l i + g·nw i` on slice `i`
(this encodes `w i ≥ l i` and `w i ≡ l i (mod g)`).

The statement does not follow from the step-1 lemma `event_merge` by rescaling, because the
priorities `p i` need not be divisible by `g`; the proof is the same down-set argument.
-/

section EventMergeStep

variable {ι : Type*} [LinearOrder ι]

/-- `D` is an initial segment ("down-set") of the events `(i, m)` in the order of their
keys. -/
def IsInitialStep (p l : ι → ℤ) (g : ℤ) (D : Finset (ι × ℕ)) : Prop :=
  ∀ e ∈ D, ∀ (i : ι) (m : ℕ),
    key p i (l i + g * m) ≤ key p e.1 (l e.1 + g * e.2) → (i, m) ∈ D

/-- **Event merge in steps of `g`, part (a), abstract form (N11).**  Let `D` be an initial
segment of the events with more than `(R - Σ l) / g` elements (for instance the first
`K = ⌊(R - Σ l)/g⌋ + 1` events).  For every completion with weights `l i + g·nw i` and
`Σ (l i + g·nw i) ≤ R`, the event `(v, nw v)` of LEAST key among the completion's events
lies in `D`. -/
theorem least_event_mem_initial_step [Fintype ι] {p l : ι → ℤ} {g : ℤ} (hg : 0 < g)
    {nw : ι → ℕ} {R : ℤ} {D : Finset (ι × ℕ)} (hD : IsInitialStep p l g D)
    (hK : R - ∑ i, l i < g * (D.card : ℤ)) (hR : ∑ i, (l i + g * (nw i : ℤ)) ≤ R)
    {v : ι} (hv : ∀ i, key p v (l v + g * (nw v : ℤ)) ≤ key p i (l i + g * (nw i : ℤ))) :
    (v, nw v) ∈ D := by
  by_contra hcon
  have hlt : ∀ e ∈ D, e.2 < nw e.1 := by
    intro e he
    by_contra hge
    have hge' : nw e.1 ≤ e.2 := not_lt.1 hge
    have h0 : (g : ℤ) * (nw e.1 : ℤ) ≤ g * (e.2 : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hge') (le_of_lt hg)
    have h1 : (e.1, nw e.1) ∈ D :=
      hD e he e.1 (nw e.1) (key_le_key_self e.1 (by linarith))
    exact hcon (hD (e.1, nw e.1) h1 v (nw v) (hv e.1))
  have hfib : ∀ i, (D.filter fun e => e.1 = i).card ≤ nw i := by
    intro i
    have h1 : (D.filter fun e => e.1 = i).card ≤ (Finset.range (nw i)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro e he
        have he' := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        refine Finset.mem_coe.2 (Finset.mem_range.2 ?_)
        rw [← he'.2]
        exact hlt e he'.1
      · intro e he e' he' hsnd
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
        have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2
        exact Prod.ext (h2.trans h3.symm) hsnd
    rw [Finset.card_range] at h1
    exact h1
  have hcard : D.card = ∑ i, (D.filter fun e => e.1 = i).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := D) (t := (Finset.univ : Finset ι))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hsum : D.card ≤ ∑ i, nw i := by
    rw [hcard]
    exact Finset.sum_le_sum fun i _ => hfib i
  have h5 : (g : ℤ) * (D.card : ℤ) ≤ g * ((∑ i, nw i : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (le_of_lt hg)
  have h6 : ∑ i, (l i + g * (nw i : ℤ)) = ∑ i, l i + g * ((∑ i, nw i : ℕ) : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum]
  linarith

/-! ### The loop of `choices` (`11M:138–147`) -/

/-- The number of events taken from each slice after `n` iterations of the loop
`for(z=sum; z<=W; z+=2)`: every iteration adds one event to the slice minimising
`cap + pr`, first in slice order (`nextSlice` of `Code08.lean`, whose characterisation
`nextSlice_iff` does not depend on the step). -/
noncomputable def cntAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (g : ℤ) : ℕ → ι → ℕ
  | 0 => fun _ => 0
  | n + 1 => fun i =>
      if i = nextSlice p (fun j => l j + g * (cntAfter p l g n j : ℤ) - g) then
        cntAfter p l g n i + 1
      else cntAfter p l g n i

/-- The program's `cap` after `n` iterations: `l i - g` plus `g` per event taken. -/
noncomputable def capAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (g : ℤ) (n : ℕ) (i : ι) : ℤ :=
  l i + g * (cntAfter p l g n i : ℤ) - g

theorem cntAfter_succ [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (g : ℤ) (n : ℕ) (i : ι) :
    cntAfter p l g (n + 1) i =
      if i = nextSlice p (capAfter p l g n) then cntAfter p l g n i + 1
      else cntAfter p l g n i := rfl

theorem sum_cntAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (g : ℤ) (n : ℕ) :
    ∑ i, cntAfter p l g n i = n := by
  induction n with
  | zero => simp [cntAfter]
  | succ n ih =>
    have h : ∀ i, cntAfter p l g (n + 1) i = cntAfter p l g n i +
        if i = nextSlice p (capAfter p l g n) then 1 else 0 := by
      intro i
      rw [cntAfter_succ]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ih]
    simp

/-- Every event taken has a smaller key than every event not yet taken. -/
theorem cntAfter_initial [Fintype ι] [Nonempty ι] (p l : ι → ℤ) {g : ℤ} (hg : 0 < g) (n : ℕ) :
    ∀ (j i : ι) (m : ℕ), m < cntAfter p l g n j →
      key p j (l j + g * (m : ℤ)) < key p i (l i + g * (cntAfter p l g n i : ℤ)) := by
  induction n with
  | zero =>
    intro j i m hm
    exact absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro j i m hm
    have hmono : key p i (l i + g * (cntAfter p l g n i : ℤ))
        ≤ key p i (l i + g * (cntAfter p l g (n + 1) i : ℤ)) := by
      apply key_le_key_self
      have h1 : cntAfter p l g n i ≤ cntAfter p l g (n + 1) i := by
        rw [cntAfter_succ]
        split_ifs <;> omega
      have h2 : (g : ℤ) * (cntAfter p l g n i : ℤ) ≤ g * (cntAfter p l g (n + 1) i : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (le_of_lt hg)
      linarith
    by_cases hm' : m < cntAfter p l g n j
    · exact lt_of_lt_of_le (ih j i m hm') hmono
    · have hj : j = nextSlice p (capAfter p l g n) := by
        by_contra hne
        rw [cntAfter_succ, ite_eq_right hne] at hm
        exact hm' hm
      have hj1 : cntAfter p l g (n + 1) j = cntAfter p l g n j + 1 := by
        rw [cntAfter_succ, ite_eq_left hj]
      have hmeq : m = cntAfter p l g n j := by
        rw [hj1] at hm
        omega
      by_cases hij : i = j
      · rw [hij, hj1, hmeq]
        apply key_lt_key_self
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        linarith
      · have hi' : cntAfter p l g (n + 1) i = cntAfter p l g n i := by
          rw [cntAfter_succ, ite_eq_right (fun h => hij (h.trans hj.symm))]
        rw [hi', hmeq]
        have hle : key p j (l j + g * (cntAfter p l g n j : ℤ))
            ≤ key p i (l i + g * (cntAfter p l g n i : ℤ)) := by
          have h4 := (nextSlice_iff (p := p) (c := capAfter p l g n) (m := j)).1 hj
          have h5 := h4.1 i
          unfold capAfter at h5
          rw [key_le_iff]
          by_cases hlt : l j + g * (cntAfter p l g n j : ℤ) + p j
              < l i + g * (cntAfter p l g n i : ℤ) + p i
          · exact Or.inl hlt
          · refine Or.inr ⟨by linarith, ?_⟩
            by_contra hji
            have h6 := h4.2 i (not_le.1 hji)
            unfold capAfter at h6
            linarith
        exact lt_of_le_of_ne hle (key_ne_of_ne (Ne.symm hij) _ _)

/-- The events taken: `(i, m)` with `m < cnt i`. -/
def eventsTaken [Fintype ι] (cnt : ι → ℕ) : Finset (ι × ℕ) :=
  Finset.univ.biUnion fun i => (Finset.range (cnt i)).image fun m => (i, m)

theorem mem_eventsTaken [Fintype ι] {cnt : ι → ℕ} {i : ι} {m : ℕ} :
    (i, m) ∈ eventsTaken cnt ↔ m < cnt i := by
  simp only [eventsTaken, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, k, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨i, m, h, rfl, rfl⟩

theorem card_eventsTaken [Fintype ι] (cnt : ι → ℕ) : (eventsTaken cnt).card = ∑ i, cnt i := by
  unfold eventsTaken
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (fun k k' h => (Prod.mk.inj h).2), Finset.card_range]
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro e he he'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨k', _, h⟩ := Finset.mem_image.1 he'
    exact hij (Prod.mk.inj h).1.symm

/-- **The loop computes the first `n` events.**  After `n` iterations the events taken are
an initial segment of the merged order with exactly `n` elements. -/
theorem isInitialStep_cntAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) {g : ℤ} (hg : 0 < g)
    (n : ℕ) :
    IsInitialStep p l g (eventsTaken (cntAfter p l g n)) ∧
      (eventsTaken (cntAfter p l g n)).card = n := by
  refine ⟨?_, by rw [card_eventsTaken, sum_cntAfter]⟩
  rintro ⟨j, m'⟩ he i m hkey
  have hm' := mem_eventsTaken.1 he
  refine mem_eventsTaken.2 ?_
  by_contra hcon
  have h1 : cntAfter p l g n i ≤ m := not_lt.1 hcon
  have h2 := cntAfter_initial p l hg n j i m' hm'
  have h3 : key p i (l i + g * (cntAfter p l g n i : ℤ)) ≤ key p i (l i + g * (m : ℤ)) := by
    apply key_le_key_self
    have h4 : (g : ℤ) * (cntAfter p l g n i : ℤ) ≤ g * (m : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (le_of_lt hg)
    linarith
  have h5 : key p i (l i + g * (m : ℤ)) ≤ key p j (l j + g * (m' : ℤ)) := hkey
  exact absurd (lt_of_lt_of_le h2 (le_trans h3 h5)) (lt_irrefl _)

/-- The caps that `choices` returns: `K = ⌊(R - Σ l)/g⌋ + 1` iterations (`R = W - spent`). -/
noncomputable def capsStep [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (g R : ℤ) : ι → ℤ :=
  capAfter p l g ((R - ∑ i, l i) / g + 1).toNat

/-- **Event merge in steps of `g` (C11-R12, N11), as the search uses it.**  `l` = floors
(all of parity `ρ` for `g = 2`), `p` = the priorities `pr` of this call (they may depend on
the targets, `11M:143`; only "the same numbers for the caps and for the propagation" is
used), `R = W - spent`.  For ANY completion with slice weights `l i + g·nw i`, total
`≤ R`, and `v` the slice whose event has the least key:
* `Σ l ≤ R`;
* the weight of `v` is at most the cap that `choices` offers for `v`;
* for every other slice `u` the propagated floor
  `max (l u) (w v + p v - p u + [u < v])` (`11M:157`) is `≤ w u`.  Rounding this floor up to
  the parity `ρ` keeps it valid (`round_floor_to_parity` of `Code08.lean`). -/
theorem event_merge_step [Fintype ι] [Nonempty ι] (p l : ι → ℤ) {g : ℤ} (hg : 0 < g)
    (nw : ι → ℕ) (R : ℤ) (hR : ∑ i, (l i + g * (nw i : ℤ)) ≤ R) (v : ι)
    (hv : ∀ i, key p v (l v + g * (nw v : ℤ)) ≤ key p i (l i + g * (nw i : ℤ))) :
    ∑ i, l i ≤ R ∧ l v + g * (nw v : ℤ) ≤ capsStep p l g R v ∧
      ∀ u, u ≠ v →
        max (l u) (l v + g * (nw v : ℤ) + p v - p u + if u < v then 1 else 0)
          ≤ l u + g * (nw u : ℤ) := by
  have hnn : ∀ i, l i ≤ l i + g * (nw i : ℤ) := by
    intro i
    have h0 : 0 ≤ g * (nw i : ℤ) := mul_nonneg (le_of_lt hg) (Nat.cast_nonneg _)
    linarith
  have hsum : ∑ i, l i ≤ R := le_trans (Finset.sum_le_sum fun i _ => hnn i) hR
  have hq : 0 ≤ (R - ∑ i, l i) / g := Int.ediv_nonneg (by linarith) (le_of_lt hg)
  have hnat : (((R - ∑ i, l i) / g + 1).toNat : ℤ) = (R - ∑ i, l i) / g + 1 :=
    Int.toNat_of_nonneg (by linarith)
  obtain ⟨hinit, hcard⟩ := isInitialStep_cntAfter p l hg ((R - ∑ i, l i) / g + 1).toNat
  have hK : R - ∑ i, l i
      < g * ((eventsTaken (cntAfter p l g ((R - ∑ i, l i) / g + 1).toNat)).card : ℤ) := by
    rw [hcard, hnat, mul_add, mul_one]
    exact Int.lt_mul_ediv_self_add hg
  have hmem := least_event_mem_initial_step hg hinit hK hR hv
  have hlt := mem_eventsTaken.1 hmem
  refine ⟨hsum, ?_, fun u hu =>
    max_le (hnn u) (floor_of_least (w := fun i => l i + g * (nw i : ℤ)) hv u hu)⟩
  unfold capsStep capAfter
  have h1 : (nw v : ℤ) + 1 ≤ (cntAfter p l g ((R - ∑ i, l i) / g + 1).toNat v : ℤ) := by
    exact_mod_cast hlt
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hg)
  rw [mul_add, mul_one] at h2
  linarith

end EventMergeStep

/-! ## 7. Cells with unit columns: tight cells, one- and two-symbol words, the reach bound
(C11-R13 steps 3–4 = N14, C11-R17 step 2, C11-R18 second bound)

In code11 every symbol (local qubit) `c` of a slice flips exactly one position `e c` of a
cell ((H2′), `11G:29`).  The syndrome of a set `T` of symbols in the cell is
`syn (fun c => {e c}) T` in the notation of `Code08.lean`.
-/

section UnitCell

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

omit [DecidableEq C] in
/-- **Tight cell (C11-R13 step 4, N14).**  If the cell has unit columns and the word `T`
has at most as many symbols as its syndrome has bits, then the symbols of `T` hit
pairwise different positions, these positions are exactly the bits of the syndrome, and
`|T|` equals the syndrome weight.  In particular every symbol of `T` hits a marked
position: a candidate that does not is in no solution of a tight state. -/
theorem tight_cell (e : C → V) (T : Finset C)
    (hT : T.card ≤ wt (syn (fun c => ({e c} : Finset V)) T)) :
    supp (syn (fun c => ({e c} : Finset V)) T) = T.image e ∧ Set.InjOn e (T : Set C) ∧
      T.card = wt (syn (fun c => ({e c} : Finset V)) T) ∧
      ∀ c ∈ T, e c ∈ supp (syn (fun c => ({e c} : Finset V)) T) := by
  unfold wt at hT ⊢
  have hsub : supp (syn (fun c => ({e c} : Finset V)) T) ⊆ T.image e := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := exists_of_mem_supp_syn hx
    exact Finset.mem_image.2 ⟨c, hc, (Finset.mem_singleton.1 hxc).symm⟩
  have h1 : (T.image e).card ≤ T.card := Finset.card_image_le
  have h2 := Finset.card_le_card hsub
  have heq : supp (syn (fun c => ({e c} : Finset V)) T) = T.image e :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨heq, Finset.card_image_iff.1 (by omega), by omega, fun c hc => ?_⟩
  rw [heq]
  exact Finset.mem_image_of_mem e hc

omit [DecidableEq C] in
/-- **One-symbol test (C11-R17 step 2, `ρ = 1`).**  A word of weight one whose target in
the cell is the single bit `p` is a symbol that hits `p`.  (The loop `11M:50–54` tries the
symbol of every fibre that hits the bit of cell `e0`.) -/
theorem unit_word_one (e : C → V) {c : C} {p : V}
    (hsyn : supp (syn (fun c => ({e c} : Finset V)) {c}) = {p}) : e c = p := by
  have hw : wt (syn (fun c => ({e c} : Finset V)) ({c} : Finset C)) = 1 := by
    unfold wt
    rw [hsyn, Finset.card_singleton]
  have h := (tight_cell e {c} (by rw [hw, Finset.card_singleton])).2.2.2 c
    (Finset.mem_singleton_self c)
  rw [hsyn] at h
  exact Finset.mem_singleton.1 h

/-- **Two-symbol test (C11-R17 step 2, `ρ = 0`).**  A word of weight at most two whose
target in the cell has the two bits `t0 ≠ t1` consists of a symbol hitting `t0` and a
symbol hitting `t1`.  (The loop `11M:55–60` tries all ordered pairs of fibres.) -/
theorem unit_word_two (e : C → V) (T : Finset C) {t0 t1 : V} (h01 : t0 ≠ t1)
    (hT : T.card ≤ 2) (hsyn : supp (syn (fun c => ({e c} : Finset V)) T) = {t0, t1}) :
    ∃ c c', T = {c, c'} ∧ e c = t0 ∧ e c' = t1 := by
  have hw : wt (syn (fun c => ({e c} : Finset V)) T) = 2 := by
    unfold wt
    rw [hsyn, Finset.card_pair h01]
  obtain ⟨heq, _, hcard, _⟩ := tight_cell e T (by rw [hw]; exact hT)
  rw [hsyn] at heq
  have h0 : t0 ∈ T.image e := by
    rw [← heq]
    exact Finset.mem_insert_self t0 _
  have h1 : t1 ∈ T.image e := by
    rw [← heq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self t1)
  obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h0
  obtain ⟨c', hc', hce'⟩ := Finset.mem_image.1 h1
  have hne : c ≠ c' := by
    intro h
    rw [h, hce'] at hce
    exact h01 hce.symm
  refine ⟨c, c', ?_, hce, hce'⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    rcases Finset.mem_insert.1 hq with h | h
    · rw [h]
      exact hc
    · rw [Finset.mem_singleton.1 h]
      exact hc'
  · rw [Finset.card_pair hne, hcard, hw]

/-- If no word of weight `≤ b` with the right parity matches the targets, the weight is at
least `b + 2` (the steps "if none works, the weight is ≥ 3 / ≥ 4 / ≥ 5" of `lower`,
`11M:45–63`, and the value `b′ + 2` of `zeroes`, `11M:114–124`).  Here `w` is the weight of
the word, `lb ≤ w` a floor of the same parity, and `hno` says that weight `lb` itself was
excluded by the exhaustive test. -/
theorem floor_bump_parity {w lb ρ : ℕ} (hlb : lb ≤ w) (hw : w % 2 = ρ) (hl : lb % 2 = ρ)
    (hno : w ≠ lb) : lb + 2 ≤ w := by
  omega

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- **Reach bound, cover form (C11-R13 step 3; C11-R18, second bound).**  Two cells with
unit columns: symbol `c` hits position `e₀ c` of the first cell and `e₁ c` of the second.
Let `A`, `B` be the marked positions (every one of them is hit by a symbol of `T`), and let
`Rch` contain every position of `B` that a symbol of `T` joins to a position of `A`.  Then
`|A| + |B| ≤ |T| + |Rch|`.  (Choose one symbol per marked position; a symbol chosen twice
joins `A` to `B`.) -/
theorem reach_bound_cover {V₁ : Type*} [DecidableEq V₁] (e₀ : C → V) (e₁ : C → V₁)
    (T : Finset C) (A : Finset V) (B Rch : Finset V₁)
    (hA : ∀ x ∈ A, ∃ c ∈ T, e₀ c = x) (hB : ∀ y ∈ B, ∃ c ∈ T, e₁ c = y)
    (hR : ∀ c ∈ T, e₀ c ∈ A → e₁ c ∈ B → e₁ c ∈ Rch) :
    A.card + B.card ≤ T.card + Rch.card := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨c₀, _⟩ := hT
    have : Nonempty C := ⟨c₀⟩
    choose! cA hcAT hcAe using hA
    choose! cB hcBT hcBe using hB
    have hinjA : Set.InjOn cA (A : Set V) := by
      intro x hx x' hx' h
      rw [← hcAe x (Finset.mem_coe.1 hx), ← hcAe x' (Finset.mem_coe.1 hx'), h]
    have hinjB : Set.InjOn cB (B : Set V₁) := by
      intro y hy y' hy' h
      rw [← hcBe y (Finset.mem_coe.1 hy), ← hcBe y' (Finset.mem_coe.1 hy'), h]
    have hcardA : (A.image cA).card = A.card := Finset.card_image_of_injOn hinjA
    have hcardB : (B.image cB).card = B.card := Finset.card_image_of_injOn hinjB
    have hunion : (A.image cA ∪ B.image cB).card ≤ T.card := by
      apply Finset.card_le_card
      intro c hc
      rcases Finset.mem_union.1 hc with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        exact hcAT x hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        exact hcBT y hy
    have hinter : (A.image cA ∩ B.image cB).card ≤ Rch.card := by
      apply Finset.card_le_card_of_injOn e₁
      · intro c hc
        obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hc)
        obtain ⟨x, hx, hxc⟩ := Finset.mem_image.1 h1
        obtain ⟨y, hy, hyc⟩ := Finset.mem_image.1 h2
        refine Finset.mem_coe.2 (hR c ?_ ?_ ?_)
        · rw [← hxc]
          exact hcAT x hx
        · rw [← hxc, hcAe x hx]
          exact hx
        · rw [← hyc, hcBe y hy]
          exact hy
      · intro c hc c' hc' h
        obtain ⟨y, hy, hyc⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hc)).2
        obtain ⟨y', hy', hyc'⟩ :=
          Finset.mem_image.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hc')).2
        rw [← hyc, ← hyc', hcBe y hy, hcBe y' hy'] at h
        rw [← hyc, ← hyc', h]
    have h3 := Finset.card_union_add_card_inter (A.image cA) (B.image cB)
    omega
  · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hT
    have hAe : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨c, hc, _⟩ := hA x hx
      rw [hTe] at hc
      exact absurd hc (Finset.notMem_empty c)
    have hBe : B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨c, hc, _⟩ := hB y hy
      rw [hTe] at hc
      exact absurd hc (Finset.notMem_empty c)
    rw [hAe, hBe]
    simp

omit [DecidableEq C] in
/-- **Reach bound for the two cell syndromes (`11M:79–83`, `11L:42–45`).**  With `a`, `b`
the residual weights of `T` in the two cells and `reach` the number of marked positions of
the second cell adjacent to a marked position of the first: `a + b ≤ |T| + reach`, so there
is no `T` with `|T| ≤ left` when `reach < a + b - left`. -/
theorem reach_bound {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] (e₀ : C → V) (e₁ : C → V₁)
    (T : Finset C) (Rch : Finset V₁)
    (hR : ∀ c ∈ T, e₀ c ∈ supp (syn (fun c => ({e₀ c} : Finset V)) T) →
      e₁ c ∈ supp (syn (fun c => ({e₁ c} : Finset V₁)) T) → e₁ c ∈ Rch) :
    wt (syn (fun c => ({e₀ c} : Finset V)) T) + wt (syn (fun c => ({e₁ c} : Finset V₁)) T)
      ≤ T.card + Rch.card := by
  refine reach_bound_cover e₀ e₁ T _ _ Rch (fun x hx => ?_) (fun y hy => ?_) hR
  · obtain ⟨c, hc, hxc⟩ := exists_of_mem_supp_syn hx
    exact ⟨c, hc, (Finset.mem_singleton.1 hxc).symm⟩
  · obtain ⟨c, hc, hyc⟩ := exists_of_mem_supp_syn hy
    exact ⟨c, hc, (Finset.mem_singleton.1 hyc).symm⟩

end UnitCell

/-! ## 8. The pairing bound for T-joins (C11-R18 first bound, C12-R11; N12)

One cell, or two cells glued together.  `V` is the set of vertices (positions), `C` the
set of columns, `ends c ⊆ V` the positions that column `c` flips (one: a "monomial", a
half-edge to a ground vertex; two: a "binomial", an edge).  A set `T` of columns is an
edge set whose odd-degree vertices are exactly the marked positions `supp (syn ends T)`.
The bound says that `T` has at least as many columns as the cheapest way of splitting the
marked positions into pairs (cost: the length of a walk of binomials joining them, hence
at least their graph distance) and — if the cell has monomials — single positions
(cost 1).
-/

section TJoin

variable {V : Type*} [DecidableEq V]

/-- `Walk adj k u v`: `u` and `v` are joined by a walk of `k` edges of the graph `adj`
(so their distance is at most `k`). -/
inductive Walk (adj : V → V → Prop) : ℕ → V → V → Prop
  | refl (u : V) : Walk adj 0 u u
  | cons {u v w : V} {k : ℕ} : adj u v → Walk adj k v w → Walk adj (k + 1) u w

omit [DecidableEq V] in
theorem Walk.snoc {adj : V → V → Prop} {k : ℕ} {u v w : V} (h : Walk adj k u v)
    (hvw : adj v w) : Walk adj (k + 1) u w := by
  induction h with
  | refl u => exact Walk.cons hvw (Walk.refl w)
  | cons hab _ ih => exact Walk.cons hab (ih hvw)

/-- `Pairing adj mono X n`: the set `X` of marked positions can be split into pairs
`{u, v}`, each joined by a walk whose length is charged, and — only if `mono` holds —
single positions, charged 1 each, at total cost `n`.  The program's `pairs` (`11L:46–64`,
`mono = False`) and `pairing` (`13M:79–84`) compute the minimum of such costs with the
walk lengths replaced by the distances (`distab`), which is at most every `n` here. -/
inductive Pairing (adj : V → V → Prop) (mono : Prop) : Finset V → ℕ → Prop
  | nil : Pairing adj mono ∅ 0
  | pair {X : Finset V} {n : ℕ} (u v : V) (k : ℕ) : Pairing adj mono X n → u ∉ X → v ∉ X →
      u ≠ v → (Walk adj k u v ∨ Walk adj k v u) →
      Pairing adj mono (insert u (insert v X)) (n + k)
  | single {X : Finset V} {n : ℕ} (u : V) : Pairing adj mono X n → u ∉ X → mono →
      Pairing adj mono (insert u X) (n + 1)

/-- Moving one marked position along an edge costs at most one more. -/
theorem Pairing.replace {adj : V → V → Prop} {mono : Prop} {X : Finset V} {n : ℕ}
    (h : Pairing adj mono X n) (u v : V) (hv : v ∈ X) (hu : u ∉ X) (huv : adj u v)
    (hvu : adj v u) : ∃ m, m ≤ n + 1 ∧ Pairing adj mono (insert u (X.erase v)) m := by
  induction h with
  | nil => exact absurd hv (Finset.notMem_empty v)
  | @pair Y n₀ a b k hP ha hb hab hk ih =>
    have hua : u ≠ a := fun h => hu (by rw [h]; exact Finset.mem_insert_self a _)
    have hub : u ≠ b := fun h =>
      hu (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have huY : u ∉ Y := fun h => hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rcases Finset.mem_insert.1 hv with hva | hv'
    · have hvn : v ∉ insert b Y := by
        rw [hva]
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact hab h
        · exact ha h
      have hset : insert u ((insert a (insert b Y)).erase v) = insert u (insert b Y) := by
        rw [← hva, Finset.erase_insert hvn]
      rw [hset]
      refine ⟨n₀ + (k + 1), by omega, Pairing.pair u b (k + 1) hP huY hb hub ?_⟩
      rw [← hva] at hk
      exact hk.elim (fun h => Or.inl (Walk.cons huv h)) (fun h => Or.inr (h.snoc hvu))
    · rcases Finset.mem_insert.1 hv' with hvb | hvY
      · have hset : insert u ((insert a (insert b Y)).erase v) = insert u (insert a Y) := by
          rw [hvb, Finset.erase_insert_of_ne hab, Finset.erase_insert hb]
        rw [hset]
        refine ⟨n₀ + (k + 1), by omega, Pairing.pair u a (k + 1) hP huY ha hua ?_⟩
        rw [← hvb] at hk
        exact hk.elim (fun h => Or.inr (h.snoc hvu)) (fun h => Or.inl (Walk.cons huv h))
      · have hva : a ≠ v := fun h => ha (by rw [h]; exact hvY)
        have hvb : b ≠ v := fun h => hb (by rw [h]; exact hvY)
        obtain ⟨m, hm, hPm⟩ := ih hvY huY
        have hset : insert u ((insert a (insert b Y)).erase v)
            = insert a (insert b (insert u (Y.erase v))) := by
          rw [Finset.erase_insert_of_ne hva, Finset.erase_insert_of_ne hvb,
            Finset.insert_comm u a, Finset.insert_comm u b]
        rw [hset]
        refine ⟨m + k, by omega, Pairing.pair a b k hPm ?_ ?_ hab hk⟩
        · intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hua h.symm
          · exact ha (Finset.mem_of_mem_erase h)
        · intro h
          rcases Finset.mem_insert.1 h with h | h
          · exact hub h.symm
          · exact hb (Finset.mem_of_mem_erase h)
  | @single Y n₀ a hP ha hm ih =>
    have hua : u ≠ a := fun h => hu (by rw [h]; exact Finset.mem_insert_self a _)
    have huY : u ∉ Y := fun h => hu (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hv with hva | hvY
    · have hset : insert u ((insert a Y).erase v) = insert u Y := by
        rw [hva, Finset.erase_insert ha]
      rw [hset]
      exact ⟨n₀ + 1, by omega, Pairing.single u hP huY hm⟩
    · have hva : a ≠ v := fun h => ha (by rw [h]; exact hvY)
      obtain ⟨m, hmle, hPm⟩ := ih hvY huY
      have hset : insert u ((insert a Y).erase v) = insert a (insert u (Y.erase v)) := by
        rw [Finset.erase_insert_of_ne hva, Finset.insert_comm u a]
      rw [hset]
      refine ⟨m + 1, by omega, Pairing.single a hPm ?_ hm⟩
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hua h.symm
      · exact ha (Finset.mem_of_mem_erase h)

variable {C : Type*} [Fintype V] [DecidableEq C]

/-- **Pairing bound for a T-join (N12; C11-R18 first bound, C12-R11).**  Let every column
of `T` have at most two positions in the cell, let `adj` contain the pairs of positions
joined by a binomial column of `T` (the program's cell graph, built from all binomial
columns of the slice; it is symmetric), and let `mono` hold if `T` contains a monomial
column of the cell (the program's flag `mono[e]`).  Then the marked positions of `T` have a
pairing of cost at most `|T|`.

Proof by removing one column at a time (no path decomposition is needed): removing a
column through a marked position `u` either removes a single (monomial), or removes the
pair `{u, v}` (binomial, `v` marked), or moves the mark from `u` to `v`
(`Pairing.replace`). -/
theorem tjoin_pairing (ends : C → Finset V) (adj : V → V → Prop) (mono : Prop)
    (hsymm : ∀ x y, adj x y → adj y x) :
    ∀ T : Finset C, (∀ c ∈ T, (ends c).card ≤ 2) →
      (∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ≠ y → adj x y) →
      (∀ c ∈ T, (ends c).card = 1 → mono) →
      ∃ n, n ≤ T.card ∧ Pairing adj mono (supp (syn ends T)) n := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro h2 hadj hmono
    by_cases hX : supp (syn ends T) = ∅
    · rw [hX]
      exact ⟨0, Nat.zero_le _, Pairing.nil⟩
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hX
      obtain ⟨c, hc, huc⟩ := exists_of_mem_supp_syn hu
      obtain ⟨n', hn', hP'⟩ := ih (T.erase c) (Finset.erase_ssubset hc)
        (fun c' hc' => h2 c' (Finset.mem_of_mem_erase hc'))
        (fun c' hc' => hadj c' (Finset.mem_of_mem_erase hc'))
        (fun c' hc' => hmono c' (Finset.mem_of_mem_erase hc'))
      have hcard : (T.erase c).card + 1 = T.card := Finset.card_erase_add_one hc
      have hsyn : syn ends T = syn ends (T.erase c) + indicator (ends c) := by
        unfold syn
        rw [Finset.sum_erase_add _ _ hc]
      have hmem : ∀ q, q ∈ supp (syn ends T) ↔
          (q ∈ supp (syn ends (T.erase c)) ∧ q ∉ ends c) ∨
            (q ∉ supp (syn ends (T.erase c)) ∧ q ∈ ends c) := by
        intro q
        rw [hsyn, mem_supp_add, supp_indicator]
      generalize supp (syn ends (T.erase c)) = X' at hP' hmem
      generalize supp (syn ends T) = X at hu hmem
      have huX' : u ∉ X' := by
        rcases (hmem u).1 hu with h | h
        · exact absurd huc h.2
        · exact h.1
      have hpos : 0 < (ends c).card := Finset.card_pos.2 ⟨u, huc⟩
      have hle := h2 c hc
      by_cases h1 : (ends c).card = 1
      · -- a monomial through `u`
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        have hau : a = u := by
          rw [ha] at huc
          exact (Finset.mem_singleton.1 huc).symm
        rw [hau] at ha
        have hXeq : X = insert u X' := by
          ext q
          simp only [hmem q, ha, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨h3, _⟩ | ⟨_, h4⟩)
            · exact Or.inr h3
            · exact Or.inl h4
          · rintro (h | h)
            · rw [h]
              exact Or.inr ⟨huX', rfl⟩
            · refine Or.inl ⟨h, fun h5 => ?_⟩
              rw [h5] at h
              exact huX' h
        rw [hXeq]
        exact ⟨n' + 1, by omega, Pairing.single u hP' huX' (hmono c hc h1)⟩
      · -- a binomial `{u, v}`
        have h2c : (ends c).card = 2 := by omega
        obtain ⟨v, hvu, hends⟩ : ∃ v, v ≠ u ∧ ends c = {u, v} := by
          obtain ⟨x, y, hxy, hxye⟩ := Finset.card_eq_two.1 h2c
          rw [hxye] at huc
          rcases Finset.mem_insert.1 huc with h | h
          · exact ⟨y, by rw [h]; exact hxy.symm, by rw [hxye, h]⟩
          · have h' := Finset.mem_singleton.1 h
            exact ⟨x, by rw [h']; exact hxy, by rw [hxye, h', Finset.pair_comm]⟩
        have hvc : v ∈ ends c := by
          rw [hends]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        have hadjuv : adj u v := hadj c hc u huc v hvc (Ne.symm hvu)
        by_cases hvX : v ∈ X
        · have hvX' : v ∉ X' := by
            rcases (hmem v).1 hvX with h | h
            · exact absurd hvc h.2
            · exact h.1
          have hXeq : X = insert u (insert v X') := by
            ext q
            simp only [hmem q, hends, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (⟨h3, _⟩ | ⟨_, h4⟩)
              · exact Or.inr (Or.inr h3)
              · rcases h4 with h4 | h4
                · exact Or.inl h4
                · exact Or.inr (Or.inl h4)
            · rintro (h | h | h)
              · rw [h]
                exact Or.inr ⟨huX', Or.inl rfl⟩
              · rw [h]
                exact Or.inr ⟨hvX', Or.inr rfl⟩
              · refine Or.inl ⟨h, ?_⟩
                rintro (h5 | h5)
                · rw [h5] at h
                  exact huX' h
                · rw [h5] at h
                  exact hvX' h
          rw [hXeq]
          exact ⟨n' + 1, by omega, Pairing.pair u v 1 hP' huX' hvX' (Ne.symm hvu)
            (Or.inl (Walk.cons hadjuv (Walk.refl v)))⟩
        · have hvX' : v ∈ X' := by
            by_contra h
            exact hvX ((hmem v).2 (Or.inr ⟨h, hvc⟩))
          have hXeq : X = insert u (X'.erase v) := by
            ext q
            simp only [hmem q, hends, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
              · exact Or.inr ⟨fun h5 => h4 (Or.inr h5), h3⟩
              · rcases h4 with h4 | h4
                · exact Or.inl h4
                · rw [h4] at h3
                  exact absurd hvX' h3
            · rintro (h | ⟨h5, h6⟩)
              · rw [h]
                exact Or.inr ⟨huX', Or.inl rfl⟩
              · refine Or.inl ⟨h6, ?_⟩
                rintro (h7 | h7)
                · rw [h7] at h6
                  exact huX' h6
                · exact h5 h7
          obtain ⟨m, hm, hPm⟩ := hP'.replace u v hvX' huX' hadjuv (hsymm u v hadjuv)
          rw [hXeq]
          exact ⟨m, by omega, hPm⟩

/-- **The pairing floor is valid.**  Any number `lb` that is at most the cost of every
pairing of the marked positions — in particular the minimum that `pairs` / `pairing` /
`onelb` compute with distances — is at most `|T|`. -/
theorem pairing_floor (ends : C → Finset V) (adj : V → V → Prop) (mono : Prop)
    (hsymm : ∀ x y, adj x y → adj y x) (T : Finset C) (h2 : ∀ c ∈ T, (ends c).card ≤ 2)
    (hadj : ∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ≠ y → adj x y)
    (hmono : ∀ c ∈ T, (ends c).card = 1 → mono) {lb : ℕ}
    (hlb : ∀ n, Pairing adj mono (supp (syn ends T)) n → lb ≤ n) : lb ≤ T.card := by
  obtain ⟨n, hn, hP⟩ := tjoin_pairing ends adj mono hsymm T h2 hadj hmono
  exact le_trans (hlb n hP) hn

end TJoin

/-! ### Two cells with unit columns as one graph (C11-R18)

The symbols of a slice of code11 are the edges of a bipartite multigraph between the
positions of two cells `e`, `h`: symbol `c` joins `inl (e₀ c)` to `inr (e₁ c)`.  Its
syndrome in the glued vertex set restricts to the two cell syndromes, so `tjoin_pairing`
(with `mono = False`) applies to the pair of targets `(a, b)`. -/

section TwoCells

variable {V₀ V₁ C : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
  [DecidableEq C]

omit [Fintype V₀] [Fintype V₁] [DecidableEq C] in
theorem syn_two_cells_inl (e₀ : C → V₀) (e₁ : C → V₁) (T : Finset C) (x : V₀) :
    syn (fun c => ({Sum.inl (e₀ c), Sum.inr (e₁ c)} : Finset (V₀ ⊕ V₁))) T (Sum.inl x)
      = syn (fun c => ({e₀ c} : Finset V₀)) T x := by
  rw [syn_apply, syn_apply]
  apply Finset.sum_congr rfl
  intro c _
  unfold indicator
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]

omit [Fintype V₀] [Fintype V₁] [DecidableEq C] in
theorem syn_two_cells_inr (e₀ : C → V₀) (e₁ : C → V₁) (T : Finset C) (y : V₁) :
    syn (fun c => ({Sum.inl (e₀ c), Sum.inr (e₁ c)} : Finset (V₀ ⊕ V₁))) T (Sum.inr y)
      = syn (fun c => ({e₁ c} : Finset V₁)) T y := by
  rw [syn_apply, syn_apply]
  apply Finset.sum_congr rfl
  intro c _
  unfold indicator
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]

/-- **Two-cell pairing bound (C11-R18, first bound).**  A word `T` of a code11 slice has
at least as many symbols as some pairing of the marked positions of the two cells costs,
walks being taken in the bipartite symbol graph (`adj` contains every pair
`inl (e₀ c)`, `inr (e₁ c)`, in both directions). -/
theorem two_cell_pairing (e₀ : C → V₀) (e₁ : C → V₁) (adj : V₀ ⊕ V₁ → V₀ ⊕ V₁ → Prop)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hadj : ∀ c, adj (Sum.inl (e₀ c)) (Sum.inr (e₁ c))) (T : Finset C) :
    ∃ n, n ≤ T.card ∧ Pairing adj False
      (supp (syn (fun c => ({Sum.inl (e₀ c), Sum.inr (e₁ c)} : Finset (V₀ ⊕ V₁))) T)) n := by
  refine tjoin_pairing _ adj False hsymm T (fun c _ => ?_) (fun c _ x hx y hy hxy => ?_)
    (fun c _ h => ?_)
  · rw [Finset.card_pair (by simp)]
  · rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx, Finset.mem_singleton.1 hy]
      exact hadj c
    · rw [Finset.mem_singleton.1 hx, hy]
      exact hsymm _ _ (hadj c)
    · exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hxy
  · rw [Finset.card_pair (by simp)] at h
    omega

end TwoCells

/-! ## 9. Odd words of a unit-column cell with a single-bit syndrome (C11-R19 = N13) -/

section OddUnit

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

omit [Fintype V] [DecidableEq C] in
/-- With unit columns, bit `x` of the syndrome is the parity of the number of symbols of
`T` that hit `x`. -/
theorem unit_syn_apply (e : C → V) (T : Finset C) (x : V) :
    syn (fun c => ({e c} : Finset V)) T x = ((T.filter fun c => e c = x).card : ZMod 2) := by
  have h : (T.filter fun c => x = e c) = T.filter fun c => e c = x :=
    Finset.filter_congr (fun c _ => eq_comm)
  rw [syn_apply, ← h, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro c _
  unfold indicator
  simp only [Finset.mem_singleton]

/-- `PairUnion e S k`: the set `S` of symbols is a disjoint union of `k` pairs, the two
symbols of a pair hitting one common position of the cell. -/
inductive PairUnion (e : C → V) : Finset C → ℕ → Prop
  | nil : PairUnion e ∅ 0
  | cons {S : Finset C} {k : ℕ} (a b : C) : a ∉ S → b ∉ S → a ≠ b → e a = e b →
      PairUnion e S k → PairUnion e (insert a (insert b S)) (k + 1)

omit [Fintype V] in
theorem exists_pair_of_even_fibres (e : C → V) (S : Finset C) (hS : S.Nonempty)
    (hev : ∀ x, Even (S.filter fun c => e c = x).card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ e a = e b ∧
      ∀ x, Even (((S.erase a).erase b).filter fun c => e c = x).card := by
  obtain ⟨a, ha⟩ := hS
  have h1 : a ∈ S.filter fun c => e c = e a := Finset.mem_filter.2 ⟨ha, rfl⟩
  have h2 : 1 < (S.filter fun c => e c = e a).card := by
    obtain ⟨k, hk⟩ := hev (e a)
    have h3 := Finset.card_pos.2 ⟨a, h1⟩
    omega
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne h2 a
  obtain ⟨hbS, hbe⟩ := Finset.mem_filter.1 hb
  refine ⟨a, ha, b, hbS, Ne.symm hba, hbe.symm, fun x => ?_⟩
  rw [Finset.filter_erase, Finset.filter_erase]
  by_cases hx : e a = x
  · have ha' : a ∈ S.filter fun c => e c = x := Finset.mem_filter.2 ⟨ha, hx⟩
    have hb' : b ∈ (S.filter fun c => e c = x).erase a :=
      Finset.mem_erase.2 ⟨hba, Finset.mem_filter.2 ⟨hbS, hbe.trans hx⟩⟩
    have h4 := Finset.card_erase_add_one ha'
    have h5 := Finset.card_erase_add_one hb'
    obtain ⟨k, hk⟩ := hev x
    exact ⟨k - 1, by omega⟩
  · have ha' : a ∉ S.filter fun c => e c = x := fun h => hx (Finset.mem_filter.1 h).2
    have hb' : b ∉ S.filter fun c => e c = x :=
      fun h => hx (hbe.symm.trans (Finset.mem_filter.1 h).2)
    rw [Finset.erase_eq_of_notMem ha', Finset.erase_eq_of_notMem hb']
    exact hev x

omit [Fintype V] in
/-- A set of symbols with zero syndrome in a unit-column cell (every position hit an even
number of times) is a disjoint union of `|S| / 2` pairs with a common position. -/
theorem pairUnion_of_even_fibres (e : C → V) :
    ∀ S : Finset C, (∀ x, Even (S.filter fun c => e c = x).card) →
      PairUnion e S (S.card / 2) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hev
    by_cases hS : S = ∅
    · have h0 : (∅ : Finset C).card / 2 = 0 := by simp
      rw [hS, h0]
      exact PairUnion.nil
    · obtain ⟨a, ha, b, hb, hab, heab, hev'⟩ :=
        exists_pair_of_even_fibres e S (Finset.nonempty_iff_ne_empty.2 hS) hev
      have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
      have hss : (S.erase a).erase b ⊂ S :=
        lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
      have h1 := ih _ hss hev'
      have hc1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
      have hc2 : ((S.erase a).erase b).card + 1 = (S.erase a).card :=
        Finset.card_erase_add_one hb'
      have hS' : insert a (insert b ((S.erase a).erase b)) = S := by
        rw [Finset.insert_erase hb', Finset.insert_erase ha]
      have h2 := PairUnion.cons a b
        (fun h => Finset.notMem_erase a S (Finset.mem_of_mem_erase h))
        (Finset.notMem_erase b (S.erase a)) hab heab h1
      rw [hS'] at h2
      have h3 : ((S.erase a).erase b).card / 2 + 1 = S.card / 2 := by omega
      rw [h3] at h2
      exact h2

omit [Fintype V] in
/-- **Odd unit-column words with a single-bit syndrome (C11-R19, N13).**  If the syndrome
of `T` in a unit-column cell is the single position `p`, then `T` is one symbol `c₀`
through `p` together with `(|T| - 1) / 2` disjoint pairs of symbols, each pair hitting one
common position.  For `|T| ∈ {1, 3, 5}` these are at most two pairs: the three shapes that
the build of `triple` / `quad` (`11L:19–40`) enumerates for `p = 0`. -/
theorem odd_unit_word (e : C → V) (T : Finset C) (p : V)
    (hsyn : syn (fun c => ({e c} : Finset V)) T = indicator {p}) :
    ∃ c₀ ∈ T, e c₀ = p ∧ PairUnion e (T.erase c₀) ((T.card - 1) / 2) := by
  have hfib : ∀ x, ((T.filter fun c => e c = x).card : ZMod 2) = indicator {p} x := by
    intro x
    rw [← unit_syn_apply, hsyn]
  have hp : (T.filter fun c => e c = p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := hfib p
    rw [h0, Finset.card_empty] at h1
    unfold indicator at h1
    rw [ite_eq_left (Finset.mem_singleton_self p)] at h1
    exact zero_ne_one h1
  obtain ⟨c₀, hc₀⟩ := hp
  obtain ⟨hc₀T, hc₀p⟩ := Finset.mem_filter.1 hc₀
  have hev : ∀ x, Even ((T.erase c₀).filter fun c => e c = x).card := by
    intro x
    rw [Finset.filter_erase]
    have h1 := hfib x
    unfold indicator at h1
    by_cases hx : x = p
    · have hmem : c₀ ∈ T.filter fun c => e c = x := by
        rw [hx]
        exact hc₀
      have h2 := Finset.card_erase_add_one hmem
      rw [ite_eq_left (Finset.mem_singleton.2 hx)] at h1
      have h3 : Odd (T.filter fun c => e c = x).card := ZMod.natCast_eq_one_iff_odd.1 h1
      obtain ⟨k, hk⟩ := h3
      exact ⟨k, by omega⟩
    · have hnm : c₀ ∉ T.filter fun c => e c = x := by
        intro h
        exact hx ((Finset.mem_filter.1 h).2.symm.trans hc₀p)
      rw [Finset.erase_eq_of_notMem hnm]
      rw [ite_eq_right (fun h => hx (Finset.mem_singleton.1 h))] at h1
      exact ZMod.natCast_eq_zero_iff_even.1 h1
  have h4 := pairUnion_of_even_fibres e (T.erase c₀) hev
  rw [Finset.card_erase_of_mem hc₀T] at h4
  exact ⟨c₀, hc₀T, hc₀p, h4⟩

end OddUnit

/-! ## 10. Odd words of code11: the two root shapes (C11-R21, C11-R22; N16)

`v a` are the weights of the V rows (`a < 5`), `u j` the weights of the U columns
(`j < 9`); for an odd word all fourteen are odd (C11-R6, `common_parity` of `Code08.lean`)
and their sum is `≤ W ≤ 45`.
-/

section OddProfile

/-- Odd numbers, at most one of them equal to 1, sum to at least `3·(their number) - 2`. -/
theorem sum_ge_of_at_most_one_one {β : Type*} [Fintype β] [DecidableEq β] (u : β → ℕ)
    (hodd : ∀ j, u j % 2 = 1) (h1 : ∀ j k, u j = 1 → u k = 1 → j = k) :
    3 * Fintype.card β ≤ ∑ j, u j + 2 := by
  by_cases hex : ∃ j, u j = 1
  · obtain ⟨j₀, hj₀⟩ := hex
    have h3 : ∀ j ∈ Finset.univ.erase j₀, 3 ≤ u j := by
      intro j hj
      have hne := (Finset.mem_erase.1 hj).1
      have h4 := hodd j
      have h5 : u j ≠ 1 := fun h => hne (h1 j j₀ h hj₀)
      omega
    have h4 : ∑ _j ∈ Finset.univ.erase j₀, 3 ≤ ∑ j ∈ Finset.univ.erase j₀, u j :=
      Finset.sum_le_sum h3
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ] at h4
    have h5 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j₀)
    have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.2 ⟨j₀⟩
    omega
  · have h3 : ∀ j, 3 ≤ u j := by
      intro j
      have h4 := hodd j
      have h5 : u j ≠ 1 := fun h => hex ⟨j, h⟩
      omega
    have h4 : ∑ _j : β, 3 ≤ ∑ j, u j := Finset.sum_le_sum (fun j _ => h3 j)
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at h4
    omega

/-- Positive numbers, all but at most one of them `≥ 5`, sum to at least
`5·(their number) - 4`. -/
theorem sum_ge_of_heavy {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ)
    (hpos : ∀ a, 1 ≤ v a) (r : α) (h5 : ∀ a, a ≠ r → 5 ≤ v a) :
    5 * Fintype.card α ≤ ∑ a, v a + 4 := by
  have h3 : ∀ a ∈ Finset.univ.erase r, 5 ≤ v a := fun a ha => h5 a (Finset.mem_erase.1 ha).1
  have h4 : ∑ _a ∈ Finset.univ.erase r, 5 ≤ ∑ a ∈ Finset.univ.erase r, v a :=
    Finset.sum_le_sum h3
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ] at h4
  have h6 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ r)
  have h7 := hpos r
  have hcard : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨r⟩
  omega

/-- In a finite linear order, if two different elements have a property, the two least
such elements `j < k` exist; every `z < k` other than `j` lacks the property. -/
theorem exists_two_least {β : Type*} [LinearOrder β] [Fintype β] (p : β → Prop)
    [DecidablePred p] (h : ∃ j k, j ≠ k ∧ p j ∧ p k) :
    ∃ j k, j < k ∧ p j ∧ p k ∧ ∀ z, z < k → z ≠ j → ¬ p z := by
  obtain ⟨j₁, k₁, hne, hj₁, hk₁⟩ := h
  have hne1 : (Finset.univ.filter p).Nonempty := ⟨j₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁⟩⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j ∈ Finset.univ.filter p, ∀ z ∈ Finset.univ.filter p, j ≤ z :=
    ⟨_, Finset.min'_mem _ hne1, fun z hz => Finset.min'_le _ z hz⟩
  have hne2 : ((Finset.univ.filter p).erase j).Nonempty := by
    by_cases hjj : j₁ = j
    · exact ⟨k₁, Finset.mem_erase.2 ⟨fun h => hne (hjj.trans h.symm),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₁⟩⟩⟩
    · exact ⟨j₁, Finset.mem_erase.2 ⟨hjj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₁⟩⟩⟩
  obtain ⟨k, hk, hkmin⟩ : ∃ k ∈ (Finset.univ.filter p).erase j,
      ∀ z ∈ (Finset.univ.filter p).erase j, k ≤ z :=
    ⟨_, Finset.min'_mem _ hne2, fun z hz => Finset.min'_le _ z hz⟩
  obtain ⟨hkj, hkp⟩ := Finset.mem_erase.1 hk
  refine ⟨j, k, lt_of_le_of_ne (hjmin k hkp) (Ne.symm hkj), (Finset.mem_filter.1 hj).2,
    (Finset.mem_filter.1 hkp).2, fun z hz hzj hpz => ?_⟩
  exact absurd (hkmin z (Finset.mem_erase.2 ⟨hzj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpz⟩⟩))
    (not_le.2 hz)

/-- **Odd profile split, general form (N16).**  `α` indexes the V rows and `β` the U
columns.  If all slice weights are odd and their total is below
`5·|α| + 3·|β| - 6`, then either two different rows have weight `≤ 3`, or two columns have
weight 1. -/
theorem odd_profile_split_gen {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [LinearOrder β] (v : α → ℕ) (u : β → ℕ) (hv : ∀ a, v a % 2 = 1) (hu : ∀ j, u j % 2 = 1)
    (hW : ∑ a, v a + ∑ j, u j + 6 < 5 * Fintype.card α + 3 * Fintype.card β)
    [Nonempty α] :
    (∃ r s, r ≠ s ∧ v r ≤ 3 ∧ v s ≤ 3) ∨ ∃ j k, j < k ∧ u j = 1 ∧ u k = 1 := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  -- at most one light row
  obtain ⟨r, hr⟩ : ∃ r : α, ∀ a, a ≠ r → 5 ≤ v a := by
    by_cases hex : ∃ r, v r ≤ 3
    · obtain ⟨r, hr3⟩ := hex
      refine ⟨r, fun a har => ?_⟩
      have h3 : ¬ v a ≤ 3 := fun h => h1 ⟨a, r, har, h, hr3⟩
      have h4 := hv a
      omega
    · obtain ⟨r⟩ := ‹Nonempty α›
      refine ⟨r, fun a _ => ?_⟩
      have h3 : ¬ v a ≤ 3 := fun h => hex ⟨a, h⟩
      have h4 := hv a
      omega
  have hsv := sum_ge_of_heavy v (fun a => by have := hv a; omega) r hr
  have hsu := sum_ge_of_at_most_one_one u hu (by
    intro j k hj hk
    by_contra hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact h2 ⟨j, k, h, hj, hk⟩
    · exact h2 ⟨k, j, h, hk, hj⟩)
  omega

/-- **Odd profile split for code11 (N16; the case split between C11-R21 and C11-R22).**
Five V rows, nine U columns, all weights odd, total `≤ 45`: either two rows have weight
`≤ 3` (then the second least row has weight `≤ 3`: case A, `pairPass`), or at least two
columns have weight 1 (case B, `heavy`). -/
theorem odd_profile_split (v : Fin 5 → ℕ) (u : Fin 9 → ℕ) (hv : ∀ a, v a % 2 = 1)
    (hu : ∀ j, u j % 2 = 1) (hW : ∑ a, v a + ∑ j, u j ≤ 45) :
    (∃ r s, r ≠ s ∧ v r ≤ 3 ∧ v s ≤ 3) ∨ ∃ j k, j < k ∧ u j = 1 ∧ u k = 1 := by
  apply odd_profile_split_gen v u hv hu
  rw [Fintype.card_fin, Fintype.card_fin]
  omega

/-- **Heavy V block: two singleton U columns (C11-R22).**  If at most one V row is
lighter than 5 (row `r`; the program tries all five choices `h` of that row) and the total
is `≤ 45`, then at least two U columns have weight 1.  With `j < k` the two least such
columns, every other column `z < k` has weight `≥ 3` (and every column has weight `≥ 1`):
the floors that `heavy` (`11O:97–116`) sets. -/
theorem heavy_two_singletons (v : Fin 5 → ℕ) (u : Fin 9 → ℕ) (hv : ∀ a, v a % 2 = 1)
    (hu : ∀ j, u j % 2 = 1) (hW : ∑ a, v a + ∑ j, u j ≤ 45) (r : Fin 5)
    (hheavy : ∀ a, a ≠ r → 5 ≤ v a) :
    ∃ j k, j < k ∧ u j = 1 ∧ u k = 1 ∧ ∀ z, z < k → z ≠ j → 3 ≤ u z := by
  have hsv := sum_ge_of_heavy v (fun a => by have := hv a; omega) r hheavy
  rw [Fintype.card_fin] at hsv
  have hex : ∃ j k, j ≠ k ∧ u j = 1 ∧ u k = 1 := by
    by_contra hcon
    have hsu := sum_ge_of_at_most_one_one u hu (by
      intro j k hj hk
      by_contra hjk
      exact hcon ⟨j, k, hjk, hj, hk⟩)
    rw [Fintype.card_fin] at hsu
    omega
  obtain ⟨j, k, hjk, hj, hk, hmin⟩ := exists_two_least (fun j => u j = 1) hex
  refine ⟨j, k, hjk, hj, hk, fun z hz hzj => ?_⟩
  have h1 := hmin z hz hzj
  have h2 := hu z
  omega

/-- **The two least V rows (C11-R21 steps 1–2).**  Order the rows by (weight, index); let
`r` be the least and `s` the second.  Then `v r ≤ v s`, equality forces `r < s` (so the
cases `(1,1)` and `(3,3)` are run for `r < s` only and `(1,3)` for both orders,
`11O:117–131`), and every other row `a` has `v a ≥ v s`, strictly if `a < s`. -/
theorem two_least_rows {α : Type*} [LinearOrder α] (v : α → ℕ) {r s : α} (hrs : r ≠ s)
    (hr : ∀ a, toLex (v r, r) ≤ toLex (v a, a))
    (hs : ∀ a, a ≠ r → toLex (v s, s) ≤ toLex (v a, a)) :
    v r ≤ v s ∧ (v r = v s → r < s) ∧
      ∀ a, a ≠ r → a ≠ s → v s ≤ v a ∧ (a < s → v s < v a) := by
  have h1 := Prod.Lex.toLex_le_toLex.1 (hr s)
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  · intro heq
    rcases h1 with h | ⟨_, h⟩
    · exact absurd heq (ne_of_lt h)
    · exact lt_of_le_of_ne h hrs
  · intro a har has
    have h2 := Prod.Lex.toLex_le_toLex.1 (hs a har)
    rcases h2 with h | ⟨h, h'⟩
    · exact ⟨le_of_lt h, fun _ => h⟩
    · have h3 : v s = v a := h
      have h4 : s ≤ a := h'
      exact ⟨le_of_eq h3, fun hlt => absurd hlt (not_lt.2 h4)⟩

/-- **Case list and row floors of C11-R21.**  With all row weights odd and the second
least weight `≤ 3`: `(v r, v s)` is `(1,1)`, `(1,3)` or `(3,3)`, and the floor
`base[a] = w₂ + 2·[a < s]` (`11O:57`) is valid for every other row `a`. -/
theorem odd_rows_cases {α : Type*} [LinearOrder α] (v : α → ℕ) (hv : ∀ a, v a % 2 = 1)
    {r s : α} (hrs : r ≠ s) (hr : ∀ a, toLex (v r, r) ≤ toLex (v a, a))
    (hs : ∀ a, a ≠ r → toLex (v s, s) ≤ toLex (v a, a)) (hs3 : v s ≤ 3) :
    ((v r = 1 ∧ v s = 1 ∧ r < s) ∨ (v r = 1 ∧ v s = 3) ∨ (v r = 3 ∧ v s = 3 ∧ r < s)) ∧
      ∀ a, a ≠ r → a ≠ s → v s + (if a < s then 2 else 0) ≤ v a := by
  obtain ⟨h1, h2, h3⟩ := two_least_rows v hrs hr hs
  have hvr := hv r
  have hvs := hv s
  refine ⟨?_, fun a har has => ?_⟩
  · by_cases heq : v r = v s
    · have hlt := h2 heq
      have h4 : v s = 1 ∨ v s = 3 := by omega
      rcases h4 with h4 | h4
      · exact Or.inl ⟨by omega, h4, hlt⟩
      · exact Or.inr (Or.inr ⟨by omega, h4, hlt⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · obtain ⟨h4, h5⟩ := h3 a har has
    have hva := hv a
    split_ifs with hlt
    · have := h5 hlt
      omega
    · omega

/-- **The filter on the relative shift `δ` (C11-R21 step 4).**  For a fixed pair of shapes
and a shift, call a column `common` if both its targets are single bits, `one` if some
word of weight 1 of the column matches both targets, and `three` if some word of weight 1
or 3 does.  Hypotheses: a column of weight 1 is common and passes `one` (popcount, and the
table `one` marks every singleton), a column of weight `≤ 3` passes `three` (the table
marks every singleton and every triple).  Then the nine columns cost at least
`Σ (1 if common else 3)` — which is `27 - 2c` by `shift_base_cost` — plus 2 for every
failure, where a column failing `three` and (if common) `one` counts twice.  A shift whose
number of failures exceeds `(W - costV - 27 + 2c)/2` therefore has no completion. -/
theorem shift_filter_bound {β : Type*} [Fintype β] (u : β → ℕ) (hu : ∀ j, u j % 2 = 1)
    (common one three : β → Prop) [DecidablePred common] [DecidablePred one]
    [DecidablePred three] (hcommon : ∀ j, u j = 1 → common j) (hone : ∀ j, u j = 1 → one j)
    (hthree : ∀ j, u j ≤ 3 → three j) :
    ∑ j, (if common j then 1 else 3)
        + 2 * ∑ j, ((if three j then 0 else 1) + (if common j ∧ ¬ one j then 1 else 0))
      ≤ ∑ j, u j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h0 := hu j
  have h1 : u j = 1 → common j := hcommon j
  have h2 : u j = 1 → one j := hone j
  have h3 : u j ≤ 3 → three j := hthree j
  by_cases hc : common j <;> by_cases ho : one j <;> by_cases ht : three j
  all_goals simp only [hc, ho, ht, ite_true, ite_false, not_true_eq_false, not_false_eq_true,
    and_true, and_false, and_self]
  all_goals first
    | omega
    | (have h4 : ¬ u j = 1 := fun h => by tauto
       have h5 : ¬ u j ≤ 3 := fun h => by tauto
       omega)
    | (have h4 : ¬ u j = 1 := fun h => by tauto
       omega)
    | (have h5 : ¬ u j ≤ 3 := fun h => by tauto
       omega)

/-- The base cost of the nine columns: `Σ (1 if common else 3) + 2c = 3·|β|`, i.e.
`27 - 2c` for code11. -/
theorem shift_base_cost {β : Type*} [Fintype β] (common : β → Prop) [DecidablePred common] :
    ∑ j, (if common j then 1 else 3) + 2 * (Finset.univ.filter common).card
      = 3 * Fintype.card β := by
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h : ∀ j ∈ (Finset.univ : Finset β),
      (if common j then 1 else 3) + 2 * (if common j then 1 else 0) = 3 := by
    intro j _
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]

/-- `limit = min(allowance, 15)` does not truncate (`11O`): for `W ≤ 45`, row cost `≥ 5`
and at most nine common columns the allowance is at most 15. -/
theorem allowance_le_fifteen {W costV c : ℕ} (hW : W ≤ 45) (hV : 5 ≤ costV) (hc : c ≤ 9) :
    (W + 2 * c - costV - 27) / 2 ≤ 15 := by
  omega

end OddProfile

/-- If two different rows have weight `≤ 3`, the second least row (in (weight, index)
order) has weight `≤ 3`: the first alternative of `odd_profile_split` is "case A" of
C11-R21. -/
theorem second_least_le_three {α : Type*} [LinearOrder α] (v : α → ℕ) {r s : α}
    (hs : ∀ a, a ≠ r → toLex (v s, s) ≤ toLex (v a, a))
    (h : ∃ a b, a ≠ b ∧ v a ≤ 3 ∧ v b ≤ 3) : v s ≤ 3 := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  have key : ∀ c, c ≠ r → v c ≤ 3 → v s ≤ 3 := by
    intro c hc hc3
    rcases Prod.Lex.toLex_le_toLex.1 (hs c hc) with h1 | ⟨h1, _⟩
    · have h2 : v s < v c := h1
      omega
    · have h2 : v s = v c := h1
      omega
  by_cases har : a = r
  · exact key b (fun hbr => hab (har.trans hbr.symm)) hb
  · exact key a har ha

/-! ## 11. The lifted-product presentation: commutation and column degrees
(N15, which discharges (H5); the hypothesis of C11-R4)

The presentation of section 2 of the catalogue, for an arbitrary abelian group `G` of
positions (`Z_M`) and arbitrary offset sets `A r i` (`b` rows, `a` columns).  Qubits:
`Sum.inl (i, j, t)` is `U[i, j, t]`, `Sum.inr (r, s, t)` is `V[r, s, t]`.
`xCheck A r j t` is the syndrome row `(r, j, t)`; `zCheck A r' j' t'` is its transpose
`T(check (r', j', t'))`, a stabilizer row of the same sector.  All three programs verify at
run time that the input rows are exactly these (`11G:26–29`, `XG:22–25`) and that
`S ⊆ T(H)` (`11G:31`, `XG:27`).
-/

section LiftedProduct

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {a b : ℕ}

/-- Check `(r, j, t) = { U[i, j, t + α] : α ∈ A[r][i] } ∪ { V[r, s, t - α] : α ∈ A[s][j] }`. -/
def xCheck (A : Fin b → Fin a → Finset G) (r : Fin b) (j : Fin a) (t : G) :
    Finset ((Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)) :=
  (Finset.univ.biUnion fun i : Fin a => (A r i).image fun α => Sum.inl (i, j, t + α)) ∪
    (Finset.univ.biUnion fun s : Fin b => (A s j).image fun α => Sum.inr (r, s, t - α))

/-- The transposed check: `U[i, j, t] ↦ U[j, i, t]`, `V[r, s, t] ↦ V[s, r, t]`. -/
def zCheck (A : Fin b → Fin a → Finset G) (r' : Fin b) (j' : Fin a) (t' : G) :
    Finset ((Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)) :=
  (Finset.univ.biUnion fun i : Fin a => (A r' i).image fun β => Sum.inl (j', i, t' + β)) ∪
    (Finset.univ.biUnion fun s : Fin b => (A s j').image fun β => Sum.inr (s, r', t' - β))

theorem mem_xCheck_inl (A : Fin b → Fin a → Finset G) (r : Fin b) (j : Fin a) (t : G)
    (i₁ i₂ : Fin a) (p : G) :
    (Sum.inl (i₁, i₂, p) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)) ∈ xCheck A r j t ↔
      i₂ = j ∧ p - t ∈ A r i₁ := by
  unfold xCheck
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨i, α, hα, rfl, rfl, rfl⟩
    have h : t + α - t = α := by abel
    exact ⟨rfl, by rw [h]; exact hα⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i₁, p - t, h, rfl, rfl, by abel⟩

theorem mem_xCheck_inr (A : Fin b → Fin a → Finset G) (r : Fin b) (j : Fin a) (t : G)
    (r₁ s₁ : Fin b) (p : G) :
    (Sum.inr (r₁, s₁, p) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)) ∈ xCheck A r j t ↔
      r₁ = r ∧ t - p ∈ A s₁ j := by
  unfold xCheck
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨s, α, hα, rfl, rfl, rfl⟩
    have h : t - (t - α) = α := by abel
    exact ⟨rfl, by rw [h]; exact hα⟩
  · rintro ⟨rfl, h⟩
    exact ⟨s₁, t - p, h, rfl, rfl, by abel⟩

theorem mem_zCheck_inl (A : Fin b → Fin a → Finset G) (r' : Fin b) (j' : Fin a) (t' : G)
    (i₁ i₂ : Fin a) (p : G) :
    (Sum.inl (i₁, i₂, p) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)) ∈ zCheck A r' j' t' ↔
      i₁ = j' ∧ p - t' ∈ A r' i₂ := by
  unfold zCheck
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro ⟨i, β, hβ, rfl, rfl, rfl⟩
    have h : t' + β - t' = β := by abel
    exact ⟨rfl, by rw [h]; exact hβ⟩
  · rintro ⟨rfl, h⟩
    exact ⟨i₂, p - t', h, rfl, rfl, by abel⟩

theorem mem_zCheck_inr (A : Fin b → Fin a → Finset G) (r' : Fin b) (j' : Fin a) (t' : G)
    (s₁ r₁ : Fin b) (p : G) :
    (Sum.inr (s₁, r₁, p) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)) ∈ zCheck A r' j' t' ↔
      r₁ = r' ∧ t' - p ∈ A s₁ j' := by
  unfold zCheck
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, false_or]
  constructor
  · rintro ⟨s, β, hβ, rfl, rfl, rfl⟩
    have h : t' - (t' - β) = β := by abel
    exact ⟨rfl, by rw [h]; exact hβ⟩
  · rintro ⟨rfl, h⟩
    exact ⟨s₁, t' - p, h, rfl, rfl, by abel⟩

/-- The overlap of a check with a transposed check: the shared U qubits lie in the fibre
`U[j', j]` and the shared V qubits in `V[r, r']`, and both are indexed by the same set of
offsets `α ∈ A[r][j']` with `t + α - t' ∈ A[r'][j]`. -/
theorem xCheck_inter_zCheck (A : Fin b → Fin a → Finset G) (r r' : Fin b) (j j' : Fin a)
    (t t' : G) :
    xCheck A r j t ∩ zCheck A r' j' t' =
      ((A r j').filter fun α => t + α - t' ∈ A r' j).image
          (fun α => (Sum.inl (j', j, t + α) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G))) ∪
        ((A r j').filter fun α => t + α - t' ∈ A r' j).image
          (fun α => (Sum.inr (r, r', t' - α) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G))) := by
  ext q
  rcases q with ⟨i₁, i₂, p⟩ | ⟨r₁, s₁, p⟩
  · rw [Finset.mem_inter, mem_xCheck_inl, mem_zCheck_inl, Finset.mem_union]
    constructor
    · rintro ⟨⟨rfl, h1⟩, rfl, h2⟩
      refine Or.inl (Finset.mem_image.2 ⟨p - t, Finset.mem_filter.2 ⟨h1, ?_⟩, ?_⟩)
      · have h : t + (p - t) - t' = p - t' := by abel
        rw [h]
        exact h2
      · have h : t + (p - t) = p := by abel
        rw [h]
    · rintro (h | h)
      · obtain ⟨α, hα, heq⟩ := Finset.mem_image.1 h
        obtain ⟨hα1, hα2⟩ := Finset.mem_filter.1 hα
        have h3 := Sum.inl.inj heq
        have h4 : j' = i₁ := (Prod.mk.inj h3).1
        have h5 : j = i₂ := (Prod.mk.inj (Prod.mk.inj h3).2).1
        have h6 : t + α = p := (Prod.mk.inj (Prod.mk.inj h3).2).2
        have h7 : p - t = α := by rw [← h6]; abel
        have h8 : p - t' = t + α - t' := by rw [← h6]
        rw [← h4, ← h5, h7, h8]
        exact ⟨⟨rfl, hα1⟩, rfl, hα2⟩
      · obtain ⟨α, _, heq⟩ := Finset.mem_image.1 h
        exact absurd heq Sum.inr_ne_inl
  · rw [Finset.mem_inter, mem_xCheck_inr, mem_zCheck_inr, Finset.mem_union]
    constructor
    · rintro ⟨⟨rfl, h1⟩, rfl, h2⟩
      refine Or.inr (Finset.mem_image.2 ⟨t' - p, Finset.mem_filter.2 ⟨h2, ?_⟩, ?_⟩)
      · have h : t + (t' - p) - t' = t - p := by abel
        rw [h]
        exact h1
      · have h : t' - (t' - p) = p := by abel
        rw [h]
    · rintro (h | h)
      · obtain ⟨α, _, heq⟩ := Finset.mem_image.1 h
        exact absurd heq Sum.inl_ne_inr
      · obtain ⟨α, hα, heq⟩ := Finset.mem_image.1 h
        obtain ⟨hα1, hα2⟩ := Finset.mem_filter.1 hα
        have h3 := Sum.inr.inj heq
        have h4 : r = r₁ := (Prod.mk.inj h3).1
        have h5 : r' = s₁ := (Prod.mk.inj (Prod.mk.inj h3).2).1
        have h6 : t' - α = p := (Prod.mk.inj (Prod.mk.inj h3).2).2
        have h7 : t - p = t + α - t' := by rw [← h6]; abel
        have h8 : t' - p = α := by rw [← h6]; abel
        rw [← h4, ← h5, h7, h8]
        exact ⟨⟨rfl, hα2⟩, rfl, hα1⟩

theorem even_card_xCheck_inter_zCheck (A : Fin b → Fin a → Finset G) (r r' : Fin b)
    (j j' : Fin a) (t t' : G) : Even (xCheck A r j t ∩ zCheck A r' j' t').card := by
  have h1 : (((A r j').filter fun α => t + α - t' ∈ A r' j).image
      (fun α => (Sum.inl (j', j, t + α) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)))).card
      = ((A r j').filter fun α => t + α - t' ∈ A r' j).card :=
    Finset.card_image_of_injective _ (fun α α' h =>
      add_left_cancel (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h)).2).2)
  have h2 : (((A r j').filter fun α => t + α - t' ∈ A r' j).image
      (fun α => (Sum.inr (r, r', t' - α) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)))).card
      = ((A r j').filter fun α => t + α - t' ∈ A r' j).card :=
    Finset.card_image_of_injective _ (fun α α' h =>
      sub_right_injective (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2)
  have h3 : Disjoint
      (((A r j').filter fun α => t + α - t' ∈ A r' j).image
        (fun α => (Sum.inl (j', j, t + α) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G))))
      (((A r j').filter fun α => t + α - t' ∈ A r' j).image
        (fun α => (Sum.inr (r, r', t' - α) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G)))) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨α', _, h⟩ := Finset.mem_image.1 hq'
    exact Sum.inr_ne_inl h
  rw [xCheck_inter_zCheck, Finset.card_union_of_disjoint h3, h1, h2]
  exact ⟨_, rfl⟩

/-- **Lifted-product commutation (N15; hypothesis (H5)).**  Every check has even overlap
with every transposed check, for arbitrary offset sets.  Since `S ⊆ T(H)` is asserted at
run time, (H5) — the field `S_le_K` of `Sector`, the hypothesis `comm` of
`Sector.ofChecks` — need not be assumed for inputs that pass `geometry.py`. -/
theorem lifted_product_comm [Fintype G] (A : Fin b → Fin a → Finset G) (r r' : Fin b)
    (j j' : Fin a) (t t' : G) :
    parityOn (xCheck A r j t) (indicator (zCheck A r' j' t')) = 0 := by
  rw [parityOn_eq_card, supp_indicator, Finset.inter_comm]
  exact ZMod.natCast_eq_zero_iff_even.2 (even_card_xCheck_inter_zCheck A r r' j j' t t')

/-- The same with the roles exchanged (the hypothesis `comm'` of `excluded_exchange`,
C11-R3 / C12-R3). -/
theorem lifted_product_comm' [Fintype G] (A : Fin b → Fin a → Finset G) (r r' : Fin b)
    (j j' : Fin a) (t t' : G) :
    parityOn (zCheck A r' j' t') (indicator (xCheck A r j t)) = 0 := by
  rw [parityOn_eq_card, supp_indicator]
  exact ZMod.natCast_eq_zero_iff_even.2 (even_card_xCheck_inter_zCheck A r r' j j' t t')

/-- A U qubit `U[i₁, i₂, p]` lies in `Σ_r |A[r][i₁]|` checks. -/
theorem xCheck_degree_inl [Fintype G] (A : Fin b → Fin a → Finset G) (i₁ i₂ : Fin a) (p : G) :
    (Finset.univ.filter fun c : Fin b × Fin a × G =>
      (Sum.inl (i₁, i₂, p) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G))
        ∈ xCheck A c.1 c.2.1 c.2.2).card = ∑ r, (A r i₁).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_nbij' (fun c => (⟨c.1, p - c.2.2⟩ : (_ : Fin b) × G))
    (fun q => (q.1, i₂, p - q.2))
  · intro c hc
    have h := (mem_xCheck_inl A c.1 c.2.1 c.2.2 i₁ i₂ p).1 (Finset.mem_filter.1 hc).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, h.2⟩
  · intro q hq
    have h := (Finset.mem_sigma.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_xCheck_inl A _ _ _ i₁ i₂ p).2 ⟨rfl, ?_⟩⟩
    have h1 : p - (p - q.2) = q.2 := by abel
    show p - (p - q.2) ∈ A q.1 i₁
    rw [h1]
    exact h
  · intro c hc
    have h := (mem_xCheck_inl A c.1 c.2.1 c.2.2 i₁ i₂ p).1 (Finset.mem_filter.1 hc).2
    have h1 : p - (p - c.2.2) = c.2.2 := by abel
    show (c.1, i₂, p - (p - c.2.2)) = c
    rw [h1, h.1]
  · intro q _
    have h1 : p - (p - q.2) = q.2 := by abel
    show (⟨q.1, p - (p - q.2)⟩ : (_ : Fin b) × G) = q
    rw [h1]

/-- A V qubit `V[r₁, s₁, p]` lies in `Σ_j |A[s₁][j]|` checks. -/
theorem xCheck_degree_inr [Fintype G] (A : Fin b → Fin a → Finset G) (r₁ s₁ : Fin b) (p : G) :
    (Finset.univ.filter fun c : Fin b × Fin a × G =>
      (Sum.inr (r₁, s₁, p) : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G))
        ∈ xCheck A c.1 c.2.1 c.2.2).card = ∑ j, (A s₁ j).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_nbij' (fun c => (⟨c.2.1, c.2.2 - p⟩ : (_ : Fin a) × G))
    (fun q => (r₁, q.1, q.2 + p))
  · intro c hc
    have h := (mem_xCheck_inr A c.1 c.2.1 c.2.2 r₁ s₁ p).1 (Finset.mem_filter.1 hc).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, h.2⟩
  · intro q hq
    have h := (Finset.mem_sigma.1 hq).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_xCheck_inr A _ _ _ r₁ s₁ p).2 ⟨rfl, ?_⟩⟩
    have h1 : q.2 + p - p = q.2 := by abel
    show q.2 + p - p ∈ A s₁ q.1
    rw [h1]
    exact h
  · intro c hc
    have h := (mem_xCheck_inr A c.1 c.2.1 c.2.2 r₁ s₁ p).1 (Finset.mem_filter.1 hc).2
    have h1 : c.2.2 - p + p = c.2.2 := by abel
    show (r₁, c.2.1, c.2.2 - p + p) = c
    rw [h1, h.1]
  · intro q _
    have h1 : q.2 + p - p = q.2 := by abel
    show (⟨q.1, q.2 + p - p⟩ : (_ : Fin a) × G) = q
    rw [h1]

/-- **Even weight for a Lee code with single offsets and odd `a`, `b` (C11-R4 with its
hypothesis discharged).**  If every offset set is a single residue (code11: (H2′)) and
`a`, `b` are odd (9 and 5), every U qubit lies in `b` checks and every V qubit in `a`
checks, so every word with zero syndrome has even weight. -/
theorem lee_even_weight [Fintype G] (A : Fin b → Fin a → Finset G)
    (hA : ∀ r i, (A r i).card = 1) (ha : Odd a) (hb : Odd b)
    {x : (Fin a × Fin a × G) ⊕ (Fin b × Fin b × G) → ZMod 2}
    (hx : x ∈ kerOf fun c : Fin b × Fin a × G => xCheck A c.1 c.2.1 c.2.2) : Even (wt x) := by
  refine even_wt_of_odd_degrees _ (fun q => ?_) hx
  rcases q with ⟨i₁, i₂, p⟩ | ⟨r₁, s₁, p⟩
  · rw [xCheck_degree_inl, Finset.sum_congr rfl (fun r _ => hA r i₁), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    exact hb
  · rw [xCheck_degree_inr, Finset.sum_congr rfl (fun j _ => hA s₁ j), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    exact ha

end LiftedProduct


end QEDVerify.Code11

/-! # code12: Lee `P^91_{3,7}` (rules C12-R1 … C12-R27; code13 shares R1–R16, R18, R19,
R22–R25)

The cover theorem, the occupied-row bound, the erasure domains and the pairing bound of
`QEDVerify.Code11` are used as they are.  New here: selector spaces, peeling, the exhaustive
enumerations of a shortened kernel, group covers, the plane rule, and three rules of the
mixed search.
-/

namespace QEDVerify.Code12

open Finset
open QEDVerify.Code08
open QEDVerify.Code11

/-- Pigeonhole: natural numbers with sum `≤ W` over a nonempty index set contain one that
is `≤ ⌊W / (number of indices)⌋`.  (`cap=W/b`, `bound=W/blocks`, `t=W/groups` in the
programs.) -/
theorem exists_le_div_of_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ)
    {W : ℕ} (h : ∑ i ∈ s, f i ≤ W) : ∃ i ∈ s, f i ≤ W / s.card := by
  by_contra hcon
  have hcon' : ∀ i ∈ s, W / s.card + 1 ≤ f i := by
    intro i hi
    by_contra hlt
    exact hcon ⟨i, hi, by omega⟩
  have h1 : ∑ _i ∈ s, (W / s.card + 1) ≤ ∑ i ∈ s, f i := Finset.sum_le_sum hcon'
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 : W < s.card * (W / s.card + 1) := Nat.lt_mul_div_succ W (Finset.card_pos.2 hs)
  omega

/-- For pairwise disjoint sets `I m`, the parts `X ∩ I m` of a set `X` have total size at
most `|X|`. -/
theorem sum_card_inter_le {ι α : Type*} [DecidableEq α] (sets : Finset ι) (I : ι → Finset α)
    (hdisj : ∀ m ∈ sets, ∀ m' ∈ sets, m ≠ m' → Disjoint (I m) (I m')) (X : Finset α) :
    ∑ m ∈ sets, (X ∩ I m).card ≤ X.card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro q hq
    obtain ⟨m, _, hqm⟩ := Finset.mem_biUnion.1 hq
    exact (Finset.mem_inter.1 hqm).1
  · intro m hm m' hm' hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right
        (hdisj m (Finset.mem_coe.1 hm) m' (Finset.mem_coe.1 hm') hne))

/-! ## 1. Selector spaces (C12-R20, R21; the cover step of C13-R19 and C13-R24; N2, N3)

`R` is the set of times of one check row (`Z_M`), a selector space `S` is a subspace of
`GF(2)^R`, its elements are read as sets of times (`supp s`).
-/

section Selector

variable {R : Type*} [Fintype R] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
/-- Restriction of the selectors to a set `O` of times. -/
def restr (S : Submodule (ZMod 2) (R → ZMod 2)) (O : Finset R) :
    S →ₗ[ZMod 2] (O → ZMod 2) where
  toFun s := fun ρ => (s : R → ZMod 2) ρ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

omit [Fintype R] [DecidableEq R] in
/-- `N(O)`: the selectors that avoid the set `O` of times. -/
def annih (S : Submodule (ZMod 2) (R → ZMod 2)) (O : Finset R) :
    Submodule (ZMod 2) (R → ZMod 2) :=
  Submodule.map S.subtype (LinearMap.ker (restr S O))

omit [Fintype R] [DecidableEq R] in
theorem mem_annih {S : Submodule (ZMod 2) (R → ZMod 2)} {O : Finset R} {x : R → ZMod 2} :
    x ∈ annih S O ↔ x ∈ S ∧ ∀ ρ ∈ O, x ρ = 0 := by
  unfold annih
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun ρ hρ => ?_⟩
    exact congrFun (LinearMap.mem_ker.1 hy) ⟨ρ, hρ⟩
  · rintro ⟨hx, h0⟩
    refine ⟨⟨x, hx⟩, LinearMap.mem_ker.2 ?_, rfl⟩
    funext ρ
    exact h0 ρ.1 ρ.2

omit [DecidableEq R] in
/-- **Annihilator dimension (C12-R20, N2).**  `dim N(O) ≥ dim S - |O|`: `N(O)` is the
kernel of the restriction `S → GF(2)^O`. -/
theorem finrank_le_annih_add_card (S : Submodule (ZMod 2) (R → ZMod 2)) (O : Finset R) :
    Module.finrank (ZMod 2) S ≤ Module.finrank (ZMod 2) (annih S O) + O.card := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (restr S O)
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (restr S O)) ≤ O.card := by
    have h3 := Submodule.finrank_le (LinearMap.range (restr S O))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
    exact h3
  have h4 : Module.finrank (ZMod 2) (annih S O)
      = Module.finrank (ZMod 2) (LinearMap.ker (restr S O)) :=
    Submodule.finrank_map_subtype_eq S _
  omega

omit [DecidableEq R] in
/-- **A selector that avoids `O` (C12-R20, N2).**  If `|O| < dim S`, some nonzero selector
vanishes on `O`. -/
theorem exists_selector_avoiding (S : Submodule (ZMod 2) (R → ZMod 2)) (O : Finset R)
    (h : O.card < Module.finrank (ZMod 2) S) : ∃ s ∈ S, s ≠ 0 ∧ ∀ ρ ∈ O, s ρ = 0 := by
  have h1 := finrank_le_annih_add_card S O
  have hpos : 0 < Module.finrank (ZMod 2) (annih S O) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hm := mem_annih.1 x.2
  exact ⟨x.1, hm.1, fun h0 => hx (Subtype.ext h0), hm.2⟩

omit [DecidableEq R] in
/-- **A plane of selectors that avoid `O` (C12-R27, N2 corollary).**  If
`|O| + 2 ≤ dim S`, there are `a ≠ b`, both nonzero, in `N(O)`; then `a + b` is a third
nonzero element of `N(O)` (`plane_third`). -/
theorem exists_plane_avoiding (S : Submodule (ZMod 2) (R → ZMod 2)) (O : Finset R)
    (h : O.card + 2 ≤ Module.finrank (ZMod 2) S) :
    ∃ a ∈ annih S O, ∃ b ∈ annih S O, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  have h1 := finrank_le_annih_add_card S O
  have hpos : 0 < Module.finrank (ZMod 2) (annih S O) := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hx0 : (x : R → ZMod 2) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hle : Submodule.span (ZMod 2) {(x : R → ZMod 2)} ≤ annih S O :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 x.2)
  have hne : Submodule.span (ZMod 2) {(x : R → ZMod 2)} ≠ annih S O := by
    intro heq
    have h3 := finrank_span_singleton (K := ZMod 2) hx0
    rw [heq] at h3
    omega
  obtain ⟨b, hbN, hbs⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle hne)
  refine ⟨x.1, x.2, b, hbN, hx0, ?_, ?_⟩
  · intro hb0
    rw [hb0] at hbs
    exact hbs (Submodule.zero_mem _)
  · intro hxb
    rw [← hxb] at hbs
    exact hbs (Submodule.mem_span_singleton_self _)

omit [Fintype R] [DecidableEq R] in
/-- The third element of a plane: for `a ≠ b` in `N(O)`, `a + b` is a nonzero element of
`N(O)`. -/
theorem plane_third {S : Submodule (ZMod 2) (R → ZMod 2)} {O : Finset R} {a b : R → ZMod 2}
    (ha : a ∈ annih S O) (hb : b ∈ annih S O) (hab : a ≠ b) :
    a + b ∈ annih S O ∧ a + b ≠ 0 := by
  refine ⟨Submodule.add_mem _ ha hb, fun h0 => hab ?_⟩
  funext ρ
  exact zmod2_eq_of_add_eq_zero (congrFun h0 ρ)

variable {Cd : Type*} [Fintype Cd] [DecidableEq Cd]

omit [DecidableEq Cd] in
/-- **Selector cover (C12-R20 statement, N3).**  If the occupied times of `x` are fewer
than `dim S`, some nonzero selector `s` avoids them, and then `x ⊆ Dom(s)`: no coordinate
of `x` is incident to a time of `s`. -/
theorem selector_cover (inc : Cd → Finset R) (S : Submodule (ZMod 2) (R → ZMod 2))
    (x : Finset Cd) (h : (occ inc x).card < Module.finrank (ZMod 2) S) :
    ∃ s ∈ S, s ≠ 0 ∧ x ⊆ dom inc (supp s) := by
  obtain ⟨s, hs, hs0, hvan⟩ := exists_selector_avoiding S (occ inc x) h
  refine ⟨s, hs, hs0, subset_dom ?_⟩
  rw [Finset.disjoint_left]
  intro ρ hρ hρs
  exact (mem_supp.1 hρs) (hvan ρ hρ)

/-- **Selector cover for a factor-kernel word (C12-R19 + R20; C13-R18 + R19 "Cover").**
With column weight `≤ 2` in the check row and `wt y < dim S` (the programs require
`D > W`: `12PU:252` asserts `Σ d > W`, `13S:20–25` asserts the computed rank `> cutoff`),
every kernel word `y` of weight `≤ W` lies in `𝒦(Dom(s))` for a nonzero selector `s`. -/
theorem selector_cover_ker (inc : Cd → Finset R) (S : Submodule (ZMod 2) (R → ZMod 2))
    (y : Cd → ZMod 2) (h2 : ∀ c, y c ≠ 0 → (inc c).card ≤ 2)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0)
    (hW : wt y < Module.finrank (ZMod 2) S) :
    ∃ s ∈ S, s ≠ 0 ∧ supp y ⊆ dom inc (supp s) :=
  selector_cover inc S (supp y) (lt_of_le_of_lt (occ_card_le_wt inc y h2 hker) hW)

omit [Fintype R] in
/-- **Erasure domains are equivariant (C12-R21, second half; section 2 "Selector
rotation").**  If the translation `σ` of the coordinates and the rotation `ρ` of the times
are compatible with the incidence (`H_U` is circulant), then
`τ^k Dom(E) ⊆ Dom(rot_k E)`: a word of `𝒦(Dom(s))` translates into `𝒦(Dom(rot_k s))`. -/
theorem dom_equivariant (inc : Cd → Finset R) (σ : Equiv.Perm Cd) (ρ : Equiv.Perm R)
    (hinc : ∀ c, inc (σ c) = (inc c).image ρ) (E : Finset R) {x : Finset Cd}
    (hx : x ⊆ dom inc E) : x.image σ ⊆ dom inc (E.image ρ) := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
  have h1 := (Finset.mem_filter.1 (hx hc')).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hinc, Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 ht'
  rw [ρ.injective hab] at hb
  exact Finset.disjoint_left.1 h1 ha hb

/-- **Cover by the listed masks (C12-R20 + R21; C13-R19 "Cover").**  `Γ` indexes the
rotations used for normalisation (all `M` rotations in code12, the 15 rotations by
multiples of 5 in code13).  `Listed` is the set of erased time sets that the mask loop
visits; `hlist` says that it contains a rotation of every nonzero selector
(`exists_first_nonzero_least` below is the reason).  Then every set `x` of coordinates
with fewer than `dim S` occupied times has a translate inside `Dom(E)` for a listed `E`.
This is hypothesis `hcovL` of `cover_of_factor`. -/
theorem listed_selector_cover {Γ : Type*} (inc : Cd → Finset R)
    (S : Submodule (ZMod 2) (R → ZMod 2)) (σ : Γ → Equiv.Perm Cd) (ρ : Γ → Equiv.Perm R)
    (hinc : ∀ γ c, inc (σ γ c) = (inc c).image (ρ γ)) (Listed : Set (Finset R))
    (hlist : ∀ s ∈ S, s ≠ 0 → ∃ γ, (supp s).image (ρ γ) ∈ Listed)
    (x : Finset Cd) (h : (occ inc x).card < Module.finrank (ZMod 2) S) :
    ∃ γ, ∃ E ∈ Listed, x.image (σ γ) ⊆ dom inc E := by
  obtain ⟨s, hs, hs0, hsub⟩ := selector_cover inc S x h
  obtain ⟨γ, hγ⟩ := hlist s hs hs0
  exact ⟨γ, _, hγ, dom_equivariant inc (σ γ) (ρ γ) (hinc γ) _ hsub⟩

end Selector

/-- **Normal form of a selector under rotation (C12-R21 first half; C13-R19 (a)).**
A selector is given by its components `c e` (code12: one component per cyclic summand;
code13: the coefficients `c_e ∈ GF(16)` of `P`).  A rotation `γ` acts on every component
separately (`act γ e`) and maps zero to zero and nonzero to nonzero.  Then every nonzero
selector has a rotation whose FIRST nonzero component is the least among all rotations of
that component — and the mask loops (`12PU:229–233` with `12PL:41–54`; `gen`, `13S:27–40`)
visit exactly the selectors of this form, with arbitrary later components. -/
theorem exists_first_nonzero_least {n : ℕ} {A Γ : Type*} [Zero A] [LinearOrder A]
    [Fintype Γ] [Nonempty Γ] (act : Γ → Fin n → A → A)
    (h0 : ∀ γ e a, act γ e a = 0 ↔ a = 0) (c : Fin n → A) (hc : c ≠ 0) :
    ∃ γ : Γ, ∃ e : Fin n, (∀ e', e' < e → act γ e' (c e') = 0) ∧ act γ e (c e) ≠ 0 ∧
      ∀ γ' : Γ, act γ e (c e) ≤ act γ' e (c e) := by
  obtain ⟨e₁, he₁⟩ := Function.ne_iff.1 hc
  have hne : (Finset.univ.filter fun e => c e ≠ 0).Nonempty :=
    ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, he₁⟩⟩
  obtain ⟨e, he, hemin⟩ : ∃ e ∈ Finset.univ.filter (fun e => c e ≠ 0),
      ∀ z ∈ Finset.univ.filter (fun e => c e ≠ 0), e ≤ z :=
    ⟨_, Finset.min'_mem _ hne, fun z hz => Finset.min'_le _ z hz⟩
  obtain ⟨γ, _, hγ⟩ := Finset.exists_min_image (Finset.univ : Finset Γ)
    (fun γ => act γ e (c e)) Finset.univ_nonempty
  refine ⟨γ, e, fun e' he' => ?_, ?_, fun γ' => hγ γ' (Finset.mem_univ _)⟩
  · rw [h0]
    by_contra hne'
    exact absurd (hemin e' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne'⟩)) (not_le.2 he')
  · intro h
    exact (Finset.mem_filter.1 he).2 ((h0 γ e (c e)).1 h)

/-- **Independence of cyclic summands (hypothesis (H9) of C12-R20; N21).**  Masks are
polynomials of degree `< M` over `GF(2)`; the summand of a divisor `h i` of `x^M + 1` is
spanned by the rotations `x^k · g i`, `k < deg (h i)`, of `g i = (x^M + 1) / h i`, so a
linear relation between the spanning masks of all summands is
`Σ a i · g i = 0` with `deg (a i) < deg (h i)` (no wrap-around).  If `h i` is coprime to
`g i` (true because `x^M + 1` is squarefree) and `h i ∣ g j` for `j ≠ i` (true for
pairwise coprime divisors), all `a i` vanish: the `Σ deg (h i)` masks are independent and
`dim S = D`.

That the five polynomials of `bank31.dat` satisfy the two hypotheses is a fact about a
concrete table; no program checks it (the reviewer did, by hand). -/
theorem cyclic_summands_independent {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (h g a : ι → Polynomial F) (hcop : ∀ i ∈ s, IsCoprime (h i) (g i))
    (hdvd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → h i ∣ g j)
    (hdeg : ∀ i ∈ s, (a i).degree < (h i).degree) (hsum : ∑ i ∈ s, a i * g i = 0) :
    ∀ i ∈ s, a i = 0 := by
  intro i hi
  have h1 : h i ∣ ∑ j ∈ s, a j * g j := by
    rw [hsum]
    exact dvd_zero _
  have h2 : h i ∣ ∑ j ∈ s.erase i, a j * g j :=
    Finset.dvd_sum (fun j hj => Dvd.dvd.mul_left
      (hdvd i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) _)
  have h3 : h i ∣ a i * g i := by
    rw [← Finset.add_sum_erase s _ hi] at h1
    exact (dvd_add_left h2).1 h1
  have h4 : h i ∣ a i := (hcop i hi).dvd_of_dvd_mul_right h3
  exact Polynomial.eq_zero_of_dvd_of_degree_lt h4 (hdeg i hi)

/-- The two hypotheses of `cyclic_summands_independent` for divisors of a squarefree
polynomial `f` (`x^M + 1` with `M` odd): if `f = h₁·g₁ = h₂·g₂` and `h₁`, `h₂` are coprime,
then `h₁` is coprime to `g₁` and divides `g₂`. -/
theorem summand_hypotheses {F : Type*} [Field F] {f h₁ h₂ g₁ g₂ : Polynomial F}
    (hf : Squarefree f) (e₁ : f = h₁ * g₁) (e₂ : f = h₂ * g₂) (hc : IsCoprime h₁ h₂) :
    IsCoprime h₁ g₁ ∧ h₁ ∣ g₂ := by
  refine ⟨?_, ?_⟩
  · rw [e₁] at hf
    exact (squarefree_mul_iff.1 hf).1.isCoprime
  · apply hc.dvd_of_dvd_mul_left
    rw [← e₂, e₁]
    exact dvd_mul_right _ _

/-! ## 2. Peeling (C12-R22, C13-R20; N4) -/

section Peel

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- **Peeling (N4).**  If a check meets the domain `D` in exactly one coordinate `c`, no
word of the shortened kernel `𝒦(D)` contains `c` (the check would have odd parity). -/
theorem peel_step {κ : Type*} (H : κ → Finset Q) (D : Finset Q) (k : κ) (c : Q)
    (hone : H k ∩ D = {c}) {x : Q → ZMod 2} (hx : x ∈ shortKer (kerOf H) D) : x c = 0 := by
  obtain ⟨hxK, hxD⟩ := mem_shortKer'.1 hx
  have hk : parityOn (H k) x = 0 := mem_kerOf.1 hxK k
  have h1 : ∑ q ∈ H k ∩ D, x q = parityOn (H k) x := by
    unfold parityOn
    apply Finset.sum_subset Finset.inter_subset_left
    intro q hq hqD
    exact hxD q (fun hD => hqD (Finset.mem_inter.2 ⟨hq, hD⟩))
  rw [hone, Finset.sum_singleton] at h1
  rw [h1]
  exact hk

omit [Fintype Q] in
/-- Hence `𝒦(D) = 𝒦(D ∖ {c})`. -/
theorem shortKer_erase_of_peel {κ : Type*} (H : κ → Finset Q) (D : Finset Q) (k : κ) (c : Q)
    (hone : H k ∩ D = {c}) : shortKer (kerOf H) (D.erase c) = shortKer (kerOf H) D := by
  apply le_antisymm (shortKer_mono _ (Finset.erase_subset c D))
  intro x hx
  obtain ⟨hxK, hxD⟩ := mem_shortKer'.1 hx
  refine mem_shortKer'.2 ⟨hxK, fun q hq => ?_⟩
  by_cases hqc : q = c
  · rw [hqc]
    exact peel_step H D k c hone hx
  · exact hxD q (fun hD => hq (Finset.mem_erase.2 ⟨hqc, hD⟩))

/-- `Peels H D D'`: the domain `D'` is obtained from `D` by repeated peeling steps
(`peel`, `12PU:16–28`, `13F:24–38`; the program iterates to a fixed point, which is one
such sequence). -/
inductive Peels {κ : Type*} (H : κ → Finset Q) : Finset Q → Finset Q → Prop
  | refl (D : Finset Q) : Peels H D D
  | step {D D' : Finset Q} (k : κ) (c : Q) : H k ∩ D = {c} → Peels H (D.erase c) D' →
      Peels H D D'

omit [Fintype Q] in
/-- **Iterated peeling does not change the shortened kernel (C12-R22).** -/
theorem Peels.shortKer_eq {κ : Type*} {H : κ → Finset Q} {D D' : Finset Q}
    (h : Peels H D D') : shortKer (kerOf H) D' = shortKer (kerOf H) D := by
  induction h with
  | refl D => rfl
  | step k c hone _ ih => rw [ih, shortKer_erase_of_peel H _ k c hone]

end Peel

/-! ## 3. Exhaustive enumeration of a shortened kernel
(C12-R23, R24, R25; C13-R21, R22, R23; N19, N20)

`C` is the code to be exhausted (a shortened kernel `𝒦(D)`, or a constrained subcode of
one).  Each lemma says that a certain finite list of candidates contains every word of `C`
of weight `≤ W`; the programs weigh every candidate of the list.
-/

section InfoSets

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- `I` is an information set of the code `C` with systematic basis `(b i)_{i ∈ I}`:
`b i ∩ I = {i}`, and a word of `C` that vanishes on `I` is zero. -/
structure IsInfoSet (C : Submodule (ZMod 2) (Q → ZMod 2)) (I : Finset Q)
    (b : Q → Q → ZMod 2) : Prop where
  mem : ∀ i ∈ I, b i ∈ C
  unit : ∀ i ∈ I, ∀ j ∈ I, b i j = if j = i then 1 else 0
  inj : ∀ x ∈ C, (∀ i ∈ I, x i = 0) → x = 0

/-- A word is the sum of the systematic basis vectors of its coordinates in `I`: its weight
on `I` is the number of basis vectors in its expansion. -/
theorem IsInfoSet.expand {C : Submodule (ZMod 2) (Q → ZMod 2)} {I : Finset Q}
    {b : Q → Q → ZMod 2} (h : IsInfoSet C I b) {x : Q → ZMod 2} (hx : x ∈ C) :
    x = ∑ i ∈ supp x ∩ I, b i := by
  have hsum : ∑ i ∈ supp x ∩ I, b i ∈ C :=
    C.sum_mem (fun i hi => h.mem i (Finset.mem_inter.1 hi).2)
  have hz : x + ∑ i ∈ supp x ∩ I, b i = 0 := by
    apply h.inj _ (C.add_mem hx hsum)
    intro j hj
    show x j + (∑ i ∈ supp x ∩ I, b i) j = 0
    rw [Finset.sum_apply]
    by_cases hxj : j ∈ supp x
    · have hb : ∑ i ∈ supp x ∩ I, b i j = 1 := by
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_inter.2 ⟨hxj, hj⟩)]
        · rw [h.unit j hj j hj]
          exact ite_eq_left rfl
        · intro i hi hij
          rw [h.unit i (Finset.mem_inter.1 hi).2 j hj]
          exact ite_eq_right (Ne.symm hij)
      have hx1 : x j = 1 := zmod2_ne_zero.1 (mem_supp.1 hxj)
      have h2 : x j + ∑ i ∈ supp x ∩ I, b i j = 1 + 1 := by rw [hb, hx1]
      exact h2.trans (zmod2_add_self 1)
    · have hx0 : x j = 0 := by
        by_contra h'
        exact hxj (mem_supp.2 h')
      have hb : ∑ i ∈ supp x ∩ I, b i j = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [h.unit i (Finset.mem_inter.1 hi).2 j hj]
        apply ite_eq_right
        intro hji
        rw [hji] at hxj
        exact hxj (Finset.mem_inter.1 hi).1
      have h2 : x j + ∑ i ∈ supp x ∩ I, b i j = 0 + 0 := by rw [hb, hx0]
      exact h2.trans (add_zero 0)
  funext q
  have h3 : x q + (∑ i ∈ supp x ∩ I, b i) q = 0 := congrFun hz q
  exact zmod2_eq_of_add_eq_zero h3

variable {ι : Type*}

/-- **Disjoint information sets (a) (C12-R24 (a)).**  With pairwise disjoint information
sets `I m`, `m ∈ sets`, every nonzero word has weight at least their number
(`fastinfo` returns at once if `b > W`, `12F`). -/
theorem card_le_wt_of_infosets (C : Submodule (ZMod 2) (Q → ZMod 2)) (sets : Finset ι)
    (I : ι → Finset Q) (b : ι → Q → Q → ZMod 2) (hinfo : ∀ m ∈ sets, IsInfoSet C (I m) (b m))
    (hdisj : ∀ m ∈ sets, ∀ m' ∈ sets, m ≠ m' → Disjoint (I m) (I m'))
    {x : Q → ZMod 2} (hx : x ∈ C) (hx0 : x ≠ 0) : sets.card ≤ wt x := by
  have h1 : ∀ m ∈ sets, 1 ≤ (supp x ∩ I m).card := by
    intro m hm
    by_contra hlt
    have hempty : supp x ∩ I m = ∅ := Finset.card_eq_zero.1 (by omega)
    apply hx0
    apply (hinfo m hm).inj x hx
    intro i hi
    by_contra hne
    have hmem : i ∈ supp x ∩ I m := Finset.mem_inter.2 ⟨mem_supp.2 hne, hi⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  have h2 : ∑ _m ∈ sets, 1 ≤ ∑ m ∈ sets, (supp x ∩ I m).card := Finset.sum_le_sum h1
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  exact le_trans h2 (sum_card_inter_le sets I hdisj (supp x))

/-- **Disjoint information sets (b) (C12-R24 (b), C13-R22).**  Every word of weight `≤ W`
is a sum of at most `⌊W / b⌋` vectors of the systematic basis of one of the `b` sets.
(This is the rule of `KCert` / `kenumB` in the verified checker `Check08v2`; here in
abstract form.) -/
theorem exists_few_basis_vectors (C : Submodule (ZMod 2) (Q → ZMod 2)) (sets : Finset ι)
    (hne : sets.Nonempty) (I : ι → Finset Q) (b : ι → Q → Q → ZMod 2)
    (hinfo : ∀ m ∈ sets, IsInfoSet C (I m) (b m))
    (hdisj : ∀ m ∈ sets, ∀ m' ∈ sets, m ≠ m' → Disjoint (I m) (I m'))
    {x : Q → ZMod 2} (hx : x ∈ C) {W : ℕ} (hW : wt x ≤ W) :
    ∃ m ∈ sets, ∃ J : Finset Q, J ⊆ I m ∧ J.card ≤ W / sets.card ∧ x = ∑ i ∈ J, b m i := by
  obtain ⟨m, hm, hle⟩ := exists_le_div_of_sum_le sets hne (fun m => (supp x ∩ I m).card)
    (le_trans (sum_card_inter_le sets I hdisj (supp x)) hW)
  exact ⟨m, hm, supp x ∩ I m, Finset.inter_subset_right, hle, (hinfo m hm).expand hx⟩

/-- **Disjoint information sets (c), sequential form (C12-R24 (c), N19).**  Suppose all
sums of at most `c` basis vectors have been tested for the sets in `tested`.  A word of
weight `≤ W` that was not among them has more than `c` coordinates on each of those sets
(`hunt`), and is therefore a sum of at most `⌊(W - s(c+1)) / (b - s)⌋` basis vectors of
one of the remaining sets (`s = |tested|`, `b = |sets|`; `12F:44–50`). -/
theorem exists_few_basis_vectors_seq [DecidableEq ι] (C : Submodule (ZMod 2) (Q → ZMod 2))
    (sets tested : Finset ι) (htest : tested ⊆ sets) (hlt : tested.card < sets.card)
    (I : ι → Finset Q) (b : ι → Q → Q → ZMod 2) (hinfo : ∀ m ∈ sets, IsInfoSet C (I m) (b m))
    (hdisj : ∀ m ∈ sets, ∀ m' ∈ sets, m ≠ m' → Disjoint (I m) (I m'))
    {x : Q → ZMod 2} (hx : x ∈ C) {W c : ℕ} (hW : wt x ≤ W)
    (hunt : ∀ m ∈ tested, c < (supp x ∩ I m).card) :
    ∃ m ∈ sets \ tested, ∃ J : Finset Q, J ⊆ I m ∧
      J.card ≤ (W - tested.card * (c + 1)) / (sets.card - tested.card) ∧
      x = ∑ i ∈ J, b m i := by
  have htot : ∑ m ∈ sets, (supp x ∩ I m).card ≤ W :=
    le_trans (sum_card_inter_le sets I hdisj (supp x)) hW
  have hsplit := Finset.sum_sdiff (f := fun m => (supp x ∩ I m).card) htest
  have hlow : ∑ _m ∈ tested, (c + 1) ≤ ∑ m ∈ tested, (supp x ∩ I m).card :=
    Finset.sum_le_sum (fun m hm => hunt m hm)
  rw [Finset.sum_const, smul_eq_mul] at hlow
  have hrest : ∑ m ∈ sets \ tested, (supp x ∩ I m).card ≤ W - tested.card * (c + 1) := by
    omega
  have hcard : (sets \ tested).card = sets.card - tested.card :=
    Finset.card_sdiff_of_subset htest
  have hne : (sets \ tested).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  obtain ⟨m, hm, hle⟩ := exists_le_div_of_sum_le (sets \ tested) hne
    (fun m => (supp x ∩ I m).card) hrest
  rw [hcard] at hle
  exact ⟨m, hm, supp x ∩ I m, Finset.inter_subset_right, hle,
    (hinfo m (Finset.mem_sdiff.1 hm).1).expand hx⟩

/-! ### Redundant blocks (C12-R25, C13-R23; N20) -/

/-- The block syndrome of a coordinate `c` of a block with systematic part `P` and extra
coordinates `X`, `dep e ⊆ P` being the systematic coordinates whose sum is the extra
coordinate `e`: `syn(p) = { e ∈ X : p ∈ dep e }` for `p ∈ P`, `syn(e) = {e}` for
`e ∈ X`. -/
def blockSyn (X : Finset Q) (dep : Q → Finset Q) (c : Q) : Q → ZMod 2 :=
  fun e => if e ∈ X ∧ (c = e ∨ c ∈ dep e) then 1 else 0

omit [Fintype Q] in
/-- **Parity relations of a redundant block (C12-R25, N20).**  If every extra coordinate
`e ∈ X` of every word is the sum of the systematic coordinates `dep e ⊆ P` (it is enough
to know this for a spanning set — the relation is linear —, which is how `blockinfo`
obtains it), then the part of a word of `C` inside the block has zero block syndrome. -/
theorem block_syndrome_zero (C : Submodule (ZMod 2) (Q → ZMod 2)) (P X : Finset Q)
    (dep : Q → Finset Q) (hPX : Disjoint P X) (hdepP : ∀ e ∈ X, dep e ⊆ P)
    (hdep : ∀ e ∈ X, ∀ x ∈ C, x e = ∑ p ∈ dep e, x p) {x : Q → ZMod 2} (hx : x ∈ C) :
    ∑ c ∈ P ∪ X, x c • blockSyn X dep c = 0 := by
  funext e
  rw [Finset.sum_apply]
  show ∑ c ∈ P ∪ X, x c • blockSyn X dep c e = 0
  by_cases he : e ∈ X
  · have hterm : ∀ c ∈ P ∪ X, x c • blockSyn X dep c e
        = if c ∈ insert e (dep e) then x c else 0 := by
      intro c _
      unfold blockSyn
      by_cases hc : c = e ∨ c ∈ dep e
      · rw [ite_eq_left ⟨he, hc⟩, ite_eq_left (Finset.mem_insert.2 hc), smul_eq_mul, mul_one]
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc (Finset.mem_insert.1 h)),
          smul_zero]
    have hsub : (P ∪ X) ∩ insert e (dep e) = insert e (dep e) := by
      apply Finset.inter_eq_right.2
      intro c hc
      rcases Finset.mem_insert.1 hc with h | h
      · rw [h]
        exact Finset.mem_union_right _ he
      · exact Finset.mem_union_left _ (hdepP e he h)
    have hnot : e ∉ dep e := fun h => Finset.disjoint_left.1 hPX (hdepP e he h) he
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, hsub, Finset.sum_insert hnot,
      hdep e he x hx]
    exact zmod2_add_self _
  · apply Finset.sum_eq_zero
    intro c _
    unfold blockSyn
    rw [ite_eq_right (fun h => he h.1), smul_zero]

omit [Fintype Q] in
/-- The same in the form of the catalogue: the SET `Tset = x ∩ (P ∪ X)` has
`⊕_{c ∈ Tset} syn(c) = 0`.  The program lists all such sets of size `≤ ⌊W/b⌋`. -/
theorem block_tset_syndrome_zero (C : Submodule (ZMod 2) (Q → ZMod 2)) (P X : Finset Q)
    (dep : Q → Finset Q) (hPX : Disjoint P X) (hdepP : ∀ e ∈ X, dep e ⊆ P)
    (hdep : ∀ e ∈ X, ∀ x ∈ C, x e = ∑ p ∈ dep e, x p) {x : Q → ZMod 2} (hx : x ∈ C) :
    ∑ c ∈ (P ∪ X).filter (fun c => x c ≠ 0), blockSyn X dep c = 0 := by
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) (block_syndrome_zero C P X dep hPX hdepP hdep hx)
  intro c _
  rcases zmod2_cases (x c) with h0 | h1
  · rw [ite_eq_right (fun hne => hne h0), h0, zero_smul]
  · rw [ite_eq_left (by rw [h1]; decide), h1, one_smul]

omit [Fintype Q] [DecidableEq Q] in
/-- A word is determined by its systematic part up to the subcode that vanishes there:
for each admissible `Tset` the program lists the `2^{d-r}` words of one coset. -/
theorem agree_on_systematic (C : Submodule (ZMod 2) (Q → ZMod 2)) (P : Finset Q)
    {x y : Q → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (h : ∀ p ∈ P, x p = y p) :
    x + y ∈ C ∧ ∀ p ∈ P, (x + y) p = 0 := by
  refine ⟨C.add_mem hx hy, fun p hp => ?_⟩
  show x p + y p = 0
  rw [h p hp]
  exact zmod2_add_self _

/-- The `k` least elements of a finite set of a linear order. -/
theorem exists_initial_subset {α : Type*} [LinearOrder α] (S : Finset α) :
    ∀ k, k ≤ S.card → ∃ A, A ⊆ S ∧ A.card = k ∧ ∀ a ∈ A, ∀ b ∈ S \ A, a < b := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset S, Finset.card_empty,
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | succ k ih =>
    intro hk
    obtain ⟨A, hAS, hAk, hlt⟩ := ih (by omega)
    have hne : (S \ A).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAS]
      omega
    obtain ⟨m, hm, hmin⟩ : ∃ m ∈ S \ A, ∀ z ∈ S \ A, m ≤ z :=
      ⟨_, Finset.min'_mem _ hne, fun z hz => Finset.min'_le _ z hz⟩
    obtain ⟨hmS, hmA⟩ := Finset.mem_sdiff.1 hm
    refine ⟨insert m A, ?_, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
        exact hmS
      · exact hAS h
    · rw [Finset.card_insert_of_notMem hmA, hAk]
    · intro a ha b hb
      obtain ⟨hbS, hbn⟩ := Finset.mem_sdiff.1 hb
      have hbA : b ∉ A := fun h => hbn (Finset.mem_insert_of_mem h)
      have hbm : b ≠ m := fun h => hbn (by rw [h]; exact Finset.mem_insert_self m A)
      rcases Finset.mem_insert.1 ha with h | h
      · rw [h]
        exact lt_of_le_of_ne (hmin b (Finset.mem_sdiff.2 ⟨hbS, hbA⟩)) (Ne.symm hbm)
      · exact hlt a h b (Finset.mem_sdiff.2 ⟨hbS, hbA⟩)

/-- **Meet in the middle (C12-R25, N20; `save` / `scan`, `XB:6–62`).**  A set `T` of size
`w` with `⊕_{c ∈ T} f c = 0` is the union of its first `⌊w/2⌋` elements `A` and its last
`⌈w/2⌉` elements `B`, with `⊕_A f = ⊕_B f` and `max A < min B`: the join of a stored half
with a scanned half of the same or one larger size finds it. -/
theorem meet_in_the_middle {α E : Type*} [LinearOrder α] (f : α → E → ZMod 2) (T : Finset α)
    (h0 : ∑ c ∈ T, f c = 0) :
    ∃ A B : Finset α, A ∪ B = T ∧ Disjoint A B ∧ A.card = T.card / 2 ∧
      B.card = (T.card + 1) / 2 ∧ (∀ a ∈ A, ∀ b ∈ B, a < b) ∧
      ∑ c ∈ A, f c = ∑ c ∈ B, f c := by
  obtain ⟨A, hAT, hAk, hlt⟩ := exists_initial_subset T (T.card / 2) (Nat.div_le_self _ _)
  refine ⟨A, T \ A, Finset.union_sdiff_of_subset hAT, Finset.disjoint_sdiff, hAk, ?_, hlt, ?_⟩
  · rw [Finset.card_sdiff_of_subset hAT, hAk]
    omega
  · have h1 := Finset.sum_sdiff (f := f) hAT
    rw [h0] at h1
    funext e
    have h2 : (∑ x ∈ T \ A, f x) e + (∑ x ∈ A, f x) e = 0 := congrFun h1 e
    exact (zmod2_eq_of_add_eq_zero h2).symm

/-! ### Cosets: full enumeration with pruning (C12-R23, C13-R25) -/

/-- **Fixed coordinates of a coset (C12-R23 pruning; C13-R25 = N23).**  If all vectors of
`ker` vanish on the set `F` of coordinates, every word of the coset `w + span(ker)`
contains the coordinates of `w` in `F`, so it weighs at least `|w ∩ F|`.
* C12-R23 (`enumerate`, `12PU:46–60`): `F` = the coordinates strictly above the top `p` of
  the last kernel vector, all of `ker` having top `≤ p`; the branch is cut when
  `|w ∩ F| > W`.
* C13-R25 (`finish`, `13F:174–182`): `F` = the complement of the union of the supports of
  `ker`. -/
theorem coset_fixed_coords {n : ℕ} (ker : Fin n → Q → ZMod 2) (F : Finset Q)
    (hF : ∀ i, ∀ q ∈ F, ker i q = 0) (w : Q → ZMod 2) {z : Q → ZMod 2}
    (hz : z ∈ Submodule.span (ZMod 2) (Set.range ker)) : (supp w ∩ F).card ≤ wt (w + z) := by
  obtain ⟨s, rfl⟩ := (mem_span_range_iff_subset_sum ker z).1 hz
  unfold wt
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqw, hqF⟩ := Finset.mem_inter.1 hq
  have hz0 : (∑ i ∈ s, ker i) q = 0 := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => hF i q hqF)
  have h1 : (w + ∑ i ∈ s, ker i) q = w q := by
    show w q + (∑ i ∈ s, ker i) q = w q
    rw [hz0, add_zero]
  rw [mem_supp, h1]
  exact mem_supp.1 hqw

/-- **Splitting on one basis vector (C12-R23 for `k > 20`, C13-R25).**  Over `GF(2)`,
`span (v, s) = span s ∪ (v + span s)`. -/
theorem mem_span_insert_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (s : Set M)
    (v x : M) :
    x ∈ Submodule.span (ZMod 2) (insert v s) ↔
      x ∈ Submodule.span (ZMod 2) s ∨ x + v ∈ Submodule.span (ZMod 2) s := by
  have hvv : v + v = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [← two_smul (ZMod 2) v, h2, zero_smul]
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨a, z, hz, rfl⟩
    rcases zmod2_cases a with h | h
    · left
      rw [h, zero_smul, zero_add]
      exact hz
    · right
      have h3 : a • v + z + v = z := by
        rw [h, one_smul]
        calc v + z + v = z + (v + v) := by abel
          _ = z := by rw [hvv, add_zero]
      rw [h3]
      exact hz
  · rintro (h | h)
    · exact ⟨0, x, h, by rw [zero_smul, zero_add]⟩
    · refine ⟨1, x + v, h, ?_⟩
      rw [one_smul]
      calc x = x + (v + v) := by rw [hvv, add_zero]
        _ = v + (x + v) := by abel

end InfoSets

/-! ## 4. Recursive group covers (C12-R26; N5) -/

section Groups

variable {R : Type*} [DecidableEq R]

/-- An `(n, k, t)` cover of the group `G`: every subset of `G` with at most `t` elements
lies in a member of the family.  (The checker should verify this by enumeration rather
than trust the construction in `buildcovers`, `12PU:66–101`.) -/
def IsCover (Fam : Finset (Finset R)) (G : Finset R) (t : ℕ) : Prop :=
  ∀ O, O ⊆ G → O.card ≤ t → ∃ F ∈ Fam, O ⊆ F

/-- **Pigeonhole over groups (N5).**  Among pairwise disjoint groups, a set `O` of at most
`W` times has at most `⌊W/g⌋` elements in one of the `g` groups. -/
theorem exists_group_few {ι : Type*} (groups : Finset ι) (hg : groups.Nonempty)
    (G : ι → Finset R) (hdisj : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → Disjoint (G i) (G j))
    (O : Finset R) {W : ℕ} (hO : O.card ≤ W) :
    ∃ i ∈ groups, (O ∩ G i).card ≤ W / groups.card :=
  exists_le_div_of_sum_le groups hg _ (le_trans (sum_card_inter_le groups G hdisj O) hO)

/-- **Group cover (C12-R26, N5).**  Split (part of) the times of a check row into `g`
pairwise disjoint groups and give every group a `(|G|, k, ⌊W/g⌋)` cover.  A set `x` of
coordinates with at most `W` occupied times (C12-R19: every kernel word of weight `≤ W`)
vanishes on all coordinates incident to `G i ∖ F` for some group `i` and some member `F`
of its cover: `x ⊆ Dom(G i ∖ F)`.  The program recurses on each `(G, F)`. -/
theorem group_cover {ι Cd : Type*} [Fintype Cd] [DecidableEq Cd] (inc : Cd → Finset R)
    (groups : Finset ι) (hg : groups.Nonempty) (G : ι → Finset R)
    (hdisj : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → Disjoint (G i) (G j))
    (Fam : ι → Finset (Finset R)) {W : ℕ}
    (hcov : ∀ i ∈ groups, IsCover (Fam i) (G i) (W / groups.card))
    (x : Finset Cd) (hx : (occ inc x).card ≤ W) :
    ∃ i ∈ groups, ∃ F ∈ Fam i, x ⊆ dom inc (G i \ F) := by
  obtain ⟨i, hi, hle⟩ := exists_group_few groups hg G hdisj (occ inc x) hx
  obtain ⟨F, hF, hsub⟩ := hcov i hi (occ inc x ∩ G i) Finset.inter_subset_right hle
  refine ⟨i, hi, F, hF, subset_dom ?_⟩
  rw [Finset.disjoint_left]
  intro ρ hρ hρG
  obtain ⟨hρGi, hρF⟩ := Finset.mem_sdiff.1 hρG
  exact hρF (hsub (Finset.mem_inter.2 ⟨hρ, hρGi⟩))

end Groups

/-! ## 5. The plane rule for deferred selectors (C12-R27) -/

section Planes

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Deferring does not lose words (C12-R27 "definitions", C13-R24 `process`).**  A
deferred domain `D i` is replaced by a set `E i` that contains the support of its
shortened kernel.  A kernel word that lies in all the domains `D i` lies in the shortened
kernel of the intersection of the `E i` — the domain that the plane loop
(`supp(a) ∩ supp(b) ∩ supp(a+b)`) or `exactResidual` solves. -/
theorem mem_shortKer_of_supports {ι : Type*} (K : Submodule (ZMod 2) (Q → ZMod 2))
    (D E : ι → Finset Q) (hE : ∀ i, ∀ z ∈ shortKer K (D i), supp z ⊆ E i) (Dint : Finset Q)
    (hint : ∀ q, (∀ i, q ∈ E i) → q ∈ Dint) {y : Q → ZMod 2} (hy : y ∈ K)
    (hyD : ∀ i, supp y ⊆ D i) : y ∈ shortKer K Dint := by
  refine mem_shortKer.2 ⟨hy, fun q hq => hint q (fun i => ?_)⟩
  exact hE i y (mem_shortKer.2 ⟨hy, hyD i⟩) hq

variable {Cd R : Type*} [Fintype Cd] [DecidableEq Cd] [Fintype R] [DecidableEq R]

/-- **Plane rule (C12-R27).**  `S` is the selector space of dimension `D`, `Solved s` says
that the bank phase tested every word of weight `≤ W` of `𝒦(Dom(s))` (the orbit of `s` is
not bad).  Let `y` be a factor-kernel word of weight `≤ W ≤ D - 1`, with column weight
`≤ 2` in the check row.  Then one of:
1. some nonzero solved selector avoids the occupied times of `y`: `y` was tested in the
   bank phase;
2. there is a plane `{0, a, b, a+b}` of unsolved (deferred) selectors with
   `y ⊆ Dom(a) ∩ Dom(b) ∩ Dom(a+b)`: the plane loop solves the intersection of the three
   supports, which contains `y` (`mem_shortKer_of_supports`);
3. `W = D - 1`, `y` has weight exactly `W`, occupies exactly `W` times, none of its
   coordinates is a monomial of the row (under (H7): `y` has no coordinate in fibre `r`),
   and an unsolved selector `s` has `y ⊆ Dom(s)`: the single phase, which solves
   `supp(s)` minus the monomial fibre.
For `W < D - 1` case 3 is impossible and the single phase is rightly skipped. -/
theorem plane_rule (inc : Cd → Finset R) (S : Submodule (ZMod 2) (R → ZMod 2))
    (Solved : (R → ZMod 2) → Prop) (y : Cd → ZMod 2)
    (hcol : ∀ c, y c ≠ 0 → (inc c).card ≤ 2)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0)
    {W : ℕ} (hyW : wt y ≤ W) (hWD : W + 1 ≤ Module.finrank (ZMod 2) S) :
    (∃ s ∈ S, s ≠ 0 ∧ Solved s ∧ supp y ⊆ dom inc (supp s)) ∨
    (∃ a ∈ S, ∃ b ∈ S, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ¬ Solved a ∧ ¬ Solved b ∧ ¬ Solved (a + b) ∧
      supp y ⊆ dom inc (supp a) ∧ supp y ⊆ dom inc (supp b) ∧
      supp y ⊆ dom inc (supp (a + b))) ∨
    (W + 1 = Module.finrank (ZMod 2) S ∧ wt y = W ∧ (occ inc (supp y)).card = W ∧
      (∀ c, y c ≠ 0 → (inc c).card = 2) ∧
      ∃ s ∈ S, s ≠ 0 ∧ ¬ Solved s ∧ supp y ⊆ dom inc (supp s)) := by
  have hocc := occupied_rows_bound_ker inc y hcol hker
  have hN := finrank_le_annih_add_card S (occ inc (supp y))
  have hdom : ∀ s, s ∈ annih S (occ inc (supp y)) → supp y ⊆ dom inc (supp s) := by
    intro s hs
    apply subset_dom
    rw [Finset.disjoint_left]
    intro ρ hρ hρs
    exact (mem_supp.1 hρs) ((mem_annih.1 hs).2 ρ hρ)
  by_cases h1 : ∃ s ∈ annih S (occ inc (supp y)), s ≠ 0 ∧ Solved s
  · obtain ⟨s, hs, hs0, hsol⟩ := h1
    exact Or.inl ⟨s, (mem_annih.1 hs).1, hs0, hsol, hdom s hs⟩
  · have hbad : ∀ s ∈ annih S (occ inc (supp y)), s ≠ 0 → ¬ Solved s :=
      fun s hs hs0 hsol => h1 ⟨s, hs, hs0, hsol⟩
    by_cases h2 : (occ inc (supp y)).card + 2 ≤ Module.finrank (ZMod 2) S
    · obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := exists_plane_avoiding S _ h2
      obtain ⟨hab1, hab0⟩ := plane_third ha hb hab
      exact Or.inr (Or.inl ⟨a, (mem_annih.1 ha).1, b, (mem_annih.1 hb).1, ha0, hb0, hab,
        hbad a ha ha0, hbad b hb hb0, hbad _ hab1 hab0, hdom a ha, hdom b hb, hdom _ hab1⟩)
    · have hpos : 0 < Module.finrank (ZMod 2) (annih S (occ inc (supp y))) := by omega
      obtain ⟨s, hs⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
      have hs0 : (s : R → ZMod 2) ≠ 0 := fun h0 => hs (Subtype.ext h0)
      have hm0 : ((supp y).filter fun c => (inc c).card ≤ 1).card = 0 := by omega
      refine Or.inr (Or.inr ⟨by omega, by omega, by omega, fun c hc => ?_, s.1,
        (mem_annih.1 s.2).1, hs0, hbad s.1 s.2 hs0, hdom s.1 s.2⟩)
      have hc2 := hcol c hc
      have hnot : ¬ (inc c).card ≤ 1 := by
        intro hle
        have hmem : c ∈ (supp y).filter fun c => (inc c).card ≤ 1 :=
          Finset.mem_filter.2 ⟨mem_supp.2 hc, hle⟩
        rw [Finset.card_eq_zero.1 hm0] at hmem
        exact absurd hmem (Finset.notMem_empty c)
      omega

end Planes

section PlanesExhaustive

variable {Cd R : Type*} [Fintype Cd] [DecidableEq Cd] [Fintype R] [DecidableEq R]

/-- `Code12.listed_selector_cover` for a factor-kernel word, in the form of hypothesis
`hcovL` of `cover_of_factor` (code12 with `Γ = Z_91`, code13 with `Γ = Z_15`; the local
domains are `Dom(E)`, `E` a listed mask). -/
theorem listed_selector_cover_ker {Γ : Type*} (inc : Cd → Finset R)
    (S : Submodule (ZMod 2) (R → ZMod 2)) (σ : Γ → Equiv.Perm Cd) (ρ : Γ → Equiv.Perm R)
    (hinc : ∀ γ c, inc (σ γ c) = (inc c).image (ρ γ)) (Listed : Set (Finset R))
    (hlist : ∀ s ∈ S, s ≠ 0 → ∃ γ, (supp s).image (ρ γ) ∈ Listed)
    (y : Cd → ZMod 2) (h2 : ∀ c, y c ≠ 0 → (inc c).card ≤ 2)
    (hker : ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) y = 0)
    (hW : wt y < Module.finrank (ZMod 2) S) :
    ∃ γ, ∃ E ∈ Listed, supp (permute (σ γ) y) ⊆ dom inc E := by
  obtain ⟨γ, E, hE, hsub⟩ := listed_selector_cover inc S σ ρ hinc Listed hlist (supp y)
    (lt_of_le_of_lt (occ_card_le_wt inc y h2 hker) hW)
  refine ⟨γ, E, hE, ?_⟩
  rw [supp_permute, Finset.map_eq_image]
  exact hsub

/-- **The three phases of `planes` are exhaustive (C12-R27).**  `KU z`: `z` is a
factor-kernel word (it has column weight `≤ 2` and zero syndrome in the check row);
`Tested z`: `z`, or the translate of it that the program visits, was weighed and submitted.
If
* (bank) every kernel word of weight `≤ W` in `Dom(s)` was tested, for every solved `s`,
* (planes) every kernel word of weight `≤ W` in `Dom(a) ∩ Dom(b) ∩ Dom(a+b)` was tested,
  for every plane of unsolved selectors,
* (single, only if `W = D - 1`) every kernel word of weight `≤ W` without monomial
  coordinates in `Dom(s)` was tested, for every unsolved `s`,
then every kernel word of weight `≤ W` was tested.  (The three hypotheses are stated for
all selectors; the program obtains them from the listed representatives by rotation,
`dom_equivariant`.) -/
theorem planes_exhaustive (inc : Cd → Finset R) (S : Submodule (ZMod 2) (R → ZMod 2))
    (Solved : (R → ZMod 2) → Prop) (KU Tested : (Cd → ZMod 2) → Prop)
    (hKU : ∀ z, KU z → (∀ c, z c ≠ 0 → (inc c).card ≤ 2) ∧
      ∀ ρ, parityOn (Finset.univ.filter fun c => ρ ∈ inc c) z = 0)
    {W : ℕ} (hWD : W + 1 ≤ Module.finrank (ZMod 2) S)
    (hbank : ∀ s ∈ S, s ≠ 0 → Solved s → ∀ z, KU z → wt z ≤ W →
      supp z ⊆ dom inc (supp s) → Tested z)
    (hplane : ∀ a ∈ S, ∀ b ∈ S, a ≠ 0 → b ≠ 0 → a ≠ b → ¬ Solved a → ¬ Solved b →
      ¬ Solved (a + b) → ∀ z, KU z → wt z ≤ W → supp z ⊆ dom inc (supp a) →
      supp z ⊆ dom inc (supp b) → supp z ⊆ dom inc (supp (a + b)) → Tested z)
    (hsingle : W + 1 = Module.finrank (ZMod 2) S → ∀ s ∈ S, s ≠ 0 → ¬ Solved s →
      ∀ z, KU z → wt z ≤ W → (∀ c, z c ≠ 0 → (inc c).card = 2) →
      supp z ⊆ dom inc (supp s) → Tested z) :
    ∀ y, KU y → wt y ≤ W → Tested y := by
  intro y hy hyW
  obtain ⟨hcol, hker⟩ := hKU y hy
  rcases plane_rule inc S Solved y hcol hker hyW hWD with
    ⟨s, hs, hs0, hsol, hsub⟩ | ⟨a, ha, b, hb, ha0, hb0, hab, hna, hnb, hnab, h1, h2, h3⟩ |
    ⟨hD, _, _, hmono, s, hs, hs0, hns, hsub⟩
  · exact hbank s hs hs0 hsol y hy hyW hsub
  · exact hplane a ha b hb ha0 hb0 hab hna hnb hnab y hy hyW h1 h2 h3
  · exact hsingle hD s hs hs0 hns y hy hyW hmono hsub

end PlanesExhaustive

/-! ## 6. New rules of the mixed search of code12 / code13
(C12-R13 = N17, C12-R14 = N22, C12-R12 set-valued tables = N10, C12-R17 = N18; the
single-cell floor C12-R11 is `QEDVerify.Code11.tjoin_pairing` with `mono` = "the cell has a
monomial column") -/

section FibreParity

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Fibre-parity rule (C12-R13, N17).**  One cell `(i, j)` with rows `row t`.  Under
(H7) and for a U column `j ≥ 3`, `i < 3`: the qubits of the fibre `F = U[i, j]` are
monomials of the cell (they lie in exactly one row), the qubits of the other fibres of
column `j` and of the V fibres `V[i, s]` are binomials (two rows; the offsets `A[s][j]`,
`s < 3 ≤ j`, are off the diagonal), all other qubits lie in no row.  Then every word with
zero syndrome on the cell has an even number of qubits in `F`.
(H7) is asserted by `13Pp:17` and NOT by `12Pp`. -/
theorem fibre_parity {V : Type*} [Fintype V] (row : V → Finset Q) (F : Finset Q)
    (hmono : ∀ q ∈ F, (Finset.univ.filter fun t => q ∈ row t).card = 1)
    (hbin : ∀ q, q ∉ F → (Finset.univ.filter fun t => q ∈ row t).card = 0 ∨
      (Finset.univ.filter fun t => q ∈ row t).card = 2)
    (x : Q → ZMod 2) (hx : ∀ t, parityOn (row t) x = 0) : Even (supp x ∩ F).card := by
  refine even_card_inter_of_degree_parity row F (fun q => ?_) x hx
  by_cases hq : q ∈ F
  · rw [ite_eq_left hq, hmono q hq, Nat.cast_one]
  · rw [ite_eq_right hq]
    rcases hbin q hq with h | h
    · rw [h, Nat.cast_zero]
    · rw [h]
      decide

end FibreParity

/-- **Homogeneous floors are monotone in the cell set (C12-R14 last step, N22).**  A word
that is closed (zero syndrome) on the cells of `k` is closed on every subset `k' ⊆ k`; so a
floor that is valid for `k'` is valid for `k`. -/
theorem floor_of_subset {Wd Cell : Type*} (wgt : Wd → ℕ) (zero : Wd → Cell → Prop)
    (good : Wd → Prop) {k k' : Finset Cell} (hsub : k' ⊆ k) {f : ℕ}
    (hf : ∀ w, good w → (∀ e ∈ k', zero w e) → f ≤ wgt w) :
    ∀ w, good w → (∀ e ∈ k, zero w e) → f ≤ wgt w :=
  fun w hw hz => hf w hw (fun e he => hz e (hsub he))

/-- … hence the value of `k` may be raised to the maximum over any family of subsets
(`homoFloors`, `XH:3–38`: "the value of k is raised to that of every subset"). -/
theorem floor_sup_subsets {Wd Cell : Type*} (wgt : Wd → ℕ) (zero : Wd → Cell → Prop)
    (good : Wd → Prop) (floors : Finset Cell → ℕ)
    (hvalid : ∀ k' w, good w → (∀ e ∈ k', zero w e) → floors k' ≤ wgt w)
    (k : Finset Cell) (fam : Finset (Finset Cell)) (hfam : ∀ k' ∈ fam, k' ⊆ k) :
    ∀ w, good w → (∀ e ∈ k, zero w e) → fam.sup floors ≤ wgt w :=
  fun w hw hz => Finset.sup_le (fun k' hk' => hvalid k' w hw (fun e he => hz e (hfam k' hk' he)))

/-! ### Set-valued tables (N10: `flags` / `marked` of C12-R12; `one` / `three` of C11-R21) -/

section BucketUnion

variable {Sp B Tg : Type*} [DecidableEq B] [DecidableEq Tg]

/-- A table that stores in bucket `b` the set of the tags of all enumerated supports
`P ∈ E` whose bucket index is `b` (`flags`, `marked`: tag = the weight `|P|`, and the
fibre parities; `one`, `three` of `11O:26–39`: tag = the relative shift). -/
def unionTable (E : Finset Sp) (tag : Sp → Tg) (inv : Sp → B) (b : B) : Finset Tg :=
  (E.filter fun P => inv P = b).image tag

theorem tag_mem_unionTable {E : Finset Sp} {tag : Sp → Tg} {inv : Sp → B} {P : Sp}
    (hP : P ∈ E) : tag P ∈ unionTable E tag inv (inv P) :=
  Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩, rfl⟩

/-- **Bucketed union (N10).**  Let `D` be any table that contains `unionTable` bucket by
bucket (hash collisions only add tags).  If the support `P` has an enumerated
representative with the same tag and the same bucket, then `tag P ∈ D (inv P)`: the bit of
`P`'s weight is set in `options`, the shift realised by `P` is marked in `one`/`three`.
A clear bit therefore proves that no such `P` exists. -/
theorem tag_mem_table {E : Finset Sp} {tag : Sp → Tg} {inv : Sp → B} (D : B → Finset Tg)
    (hD : ∀ b, unionTable E tag inv b ⊆ D b) (P : Sp)
    (hrep : ∃ P' ∈ E, tag P' = tag P ∧ inv P' = inv P) : tag P ∈ D (inv P) := by
  obtain ⟨P', hP', ht, hi⟩ := hrep
  rw [← ht, ← hi]
  exact hD _ (tag_mem_unionTable hP')

/-- The same when the bucket index is `g ∘ φ ∘ y` with `φ` invariant under a group action
on the values and `E` meets the orbit of the support (the set-valued companion of
`table_le_size_of_orbit` of `Code08.lean`). -/
theorem tag_mem_table_of_orbit {Γ Y B' : Type*} {E : Finset Sp} {tag : Sp → Tg}
    (act : Γ → Y → Y) (y : Sp → Y) (φ : Y → B') (g : B' → B)
    (hφ : ∀ γ a, φ (act γ a) = φ a) (D : B → Finset Tg)
    (hD : ∀ b, unionTable E tag (fun P => g (φ (y P))) b ⊆ D b) (P : Sp)
    (hrep : ∃ P' ∈ E, tag P' = tag P ∧ ∃ γ, y P' = act γ (y P)) :
    tag P ∈ D (g (φ (y P))) := by
  refine tag_mem_table (inv := fun P => g (φ (y P))) D hD P ?_
  obtain ⟨P', hP', ht, γ, hγ⟩ := hrep
  refine ⟨P', hP', ht, ?_⟩
  show g (φ (y P')) = g (φ (y P))
  rw [hγ, hφ]

end BucketUnion

/-! ### The V-root interaction bound (C12-R17, N18) -/

section Interaction

variable {V I : Type*} [Fintype V] [DecidableEq V] [LinearOrder I]

/-- The pairs `i < j` of a set of symbols. -/
def pairsLt (X : Finset I) : Finset (I × I) := (X ×ˢ X).filter fun p => p.1 < p.2

omit [Fintype V] [DecidableEq V] in
theorem pairsLt_insert (X : Finset I) (k : I) (hk : ∀ i ∈ X, i < k) :
    pairsLt (insert k X) = pairsLt X ∪ X.image (fun i => (i, k)) := by
  ext ⟨i, j⟩
  simp only [pairsLt, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi | hi, hj | hj⟩, hlt⟩
    · rw [hi, hj] at hlt
      exact absurd hlt (lt_irrefl k)
    · rw [hi] at hlt
      exact absurd (lt_trans hlt (hk j hj)) (lt_irrefl _)
    · exact Or.inr ⟨i, hi, rfl, hj.symm⟩
    · exact Or.inl ⟨⟨hi, hj⟩, hlt⟩
  · rintro (⟨⟨hi, hj⟩, hlt⟩ | ⟨i', hi', rfl, rfl⟩)
    · exact ⟨⟨Or.inr hi, Or.inr hj⟩, hlt⟩
    · exact ⟨⟨Or.inr hi', Or.inl rfl⟩, hk _ hi'⟩

omit [Fintype V] [DecidableEq V] in
theorem sum_pairsLt_insert (X : Finset I) (k : I) (hk : ∀ i ∈ X, i < k) (f : I × I → ℕ) :
    ∑ p ∈ pairsLt (insert k X), f p = ∑ p ∈ pairsLt X, f p + ∑ i ∈ X, f (i, k) := by
  rw [pairsLt_insert X k hk, Finset.sum_union, Finset.sum_image]
  · intro i _ i' _ h
    exact (Prod.mk.inj h).1
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp'
    have h1 := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
    exact absurd (hk k h1) (lt_irrefl k)

/-- **First half of N18.**  For vertex sets `a i`, `i ∈ X`:
`Σ |a i| ≤ |⊕ a i| + 2·Σ_{i<j} |a i ∩ a j|` (a vertex covered `m` times contributes
`m mod 2 ≥ m - m(m-1)`). -/
theorem sum_card_le_wt_syn (a : I → Finset V) (X : Finset I) :
    ∑ i ∈ X, (a i).card
      ≤ wt (syn a X) + 2 * ∑ p ∈ pairsLt X, (a p.1 ∩ a p.2).card := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert k X hk ih =>
    have hkX : k ∉ X := fun h => lt_irrefl k (hk k h)
    have hsyn : syn a (insert k X) = indicator (a k) + syn a X := by
      unfold syn
      rw [Finset.sum_insert hkX]
    have h1 := wt_add_add_two_mul_inter (indicator (a k)) (syn a X)
    rw [← hsyn, supp_indicator] at h1
    have hwi : wt (indicator (a k)) = (a k).card := by
      unfold wt
      rw [supp_indicator]
    rw [hwi] at h1
    have h2 : (a k ∩ supp (syn a X)).card ≤ ∑ i ∈ X, (a i ∩ a k).card := by
      have hsub : a k ∩ supp (syn a X) ⊆ X.biUnion fun i => a i ∩ a k := by
        intro q hq
        obtain ⟨hqk, hqs⟩ := Finset.mem_inter.1 hq
        obtain ⟨i, hi, hqi⟩ := exists_of_mem_supp_syn hqs
        exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_inter.2 ⟨hqi, hqk⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h6 := sum_pairsLt_insert X k hk (fun p => (a p.1 ∩ a p.2).card)
    dsimp only at h6
    rw [Finset.sum_insert hkX, h6]
    omega

omit [Fintype V] in
/-- `joined adj s`: the set `s` is two vertices joined by an edge (`ν(s) = 1`). -/
def joined (adj : V → V → Prop) (s : Finset V) : Prop :=
  ∃ x y, x ≠ y ∧ adj x y ∧ s = {x, y}

open Classical in
/-- **Second half of N18.**  A matching (indeed any set of edges) of the graph `adj`
inside `⊕ a i`, the sets `a i` having at most two vertices, has at most
`#{i : a i is an edge} + Σ_{i<j} #{adjacent pairs between a i and a j}` edges. -/
theorem matching_le_interactions (a : I → Finset V) (adj : V → V → Prop)
    (hsymm : ∀ x y, adj x y → adj y x) (X : Finset I) (h2 : ∀ i ∈ X, (a i).card ≤ 2)
    (Mt : Finset (Finset V)) (hM : IsMatching adj (supp (syn a X)) Mt) :
    Mt.card ≤ (X.filter fun i => joined adj (a i)).card
      + ∑ p ∈ pairsLt X, (((a p.1) ×ˢ (a p.2)).filter fun xy => adj xy.1 xy.2).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Mt) (fun e => ∃ i ∈ X, a i = e)
  have h1 : (Mt.filter fun e => ∃ i ∈ X, a i = e).card
      ≤ (X.filter fun i => joined adj (a i)).card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun e i => a i = e)
    · intro e he
      obtain ⟨heM, i, hi, hie⟩ := Finset.mem_filter.1 he
      obtain ⟨x, y, hxy, _, _, hadj, hexy⟩ := hM.1 e heM
      exact ⟨i, Finset.mem_filter.2 ⟨hi, x, y, hxy, hadj, hie.trans hexy⟩, hie⟩
    · intro i _ e he e' he'
      exact he.2.symm.trans he'.2
  have h3 : (Mt.filter fun e => ¬ ∃ i ∈ X, a i = e).card
      ≤ ((pairsLt X).sigma fun p =>
          ((a p.1) ×ˢ (a p.2)).filter fun xy => adj xy.1 xy.2).card := by
    apply Finset.card_le_card_of_forall_subsingleton
      (fun e (q : (_ : I × I) × V × V) => e = {q.2.1, q.2.2})
    · intro e he
      obtain ⟨heM, hno⟩ := Finset.mem_filter.1 he
      obtain ⟨x, y, hxy, hx, hy, hadj, hexy⟩ := hM.1 e heM
      obtain ⟨i, hi, hxi⟩ := exists_of_mem_supp_syn hx
      obtain ⟨j, hj, hyj⟩ := exists_of_mem_supp_syn hy
      have hij : i ≠ j := by
        intro hij
        apply hno
        refine ⟨i, hi, ?_⟩
        rw [hexy]
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          rcases Finset.mem_insert.1 hq with h | h
          · rw [h]
            exact hxi
          · rw [Finset.mem_singleton.1 h, hij]
            exact hyj
        · rw [Finset.card_pair hxy]
          exact h2 i hi
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · refine ⟨⟨(i, j), (x, y)⟩, ?_, hexy⟩
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hlt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxi, hyj⟩, hadj⟩⟩
      · refine ⟨⟨(j, i), (y, x)⟩, ?_, by rw [hexy, Finset.pair_comm]⟩
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj, hi⟩, hlt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hyj, hxi⟩, hsymm x y hadj⟩⟩
    · intro q _ e he e' he'
      exact he.2.trans he'.2.symm
  rw [Finset.card_sigma] at h3
  omega

open Classical in
/-- **V-root interaction bound (C12-R17, N18).**  One U column `j`.  The symbols `i ∈ X`
of the V row have the vertex sets `a i` in the column's cell (`|a i| ≤ 2`), so the column
must produce the target `s = ⊕ a i` there.  Let `T` be the word of the column (`ends` =
its cell columns, of weight `≤ 2`, `adj` = the cell graph, symmetric).  Then
`Σ_i (|a i| - ν(a i)) - Σ_{i<j} (2|a i ∩ a j| + e(a i, a j)) ≤ |T|`,
i.e. `baseline` minus `interactions` (`12V:7–19`) is a floor for the column weight.
Summing over the seven columns gives `E(X) ≤` the total U weight (`floors_add`). -/
theorem interaction_bound (a : I → Finset V) (adj : V → V → Prop)
    (hsymm : ∀ x y, adj x y → adj y x) (X : Finset I) (h2 : ∀ i ∈ X, (a i).card ≤ 2)
    {C : Type*} [DecidableEq C] (ends : C → Finset V) (T : Finset C)
    (hcol : ∀ c ∈ T, (ends c).card ≤ 2)
    (hadj : ∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ≠ y → adj x y)
    (hsyn : syn ends T = syn a X) :
    ∑ i ∈ X, (a i).card ≤ T.card + (X.filter fun i => joined adj (a i)).card
      + ∑ p ∈ pairsLt X, (2 * (a p.1 ∩ a p.2).card
          + (((a p.1) ×ˢ (a p.2)).filter fun xy => adj xy.1 xy.2).card) := by
  obtain ⟨Mt, hM, hcard⟩ := exists_matching_of_covers ends adj
    (T := T) (t := supp (syn ends T))
    (fun c hc => le_trans (Finset.card_le_card Finset.inter_subset_left) (hcol c hc))
    (fun c hc x hx y hy _ _ hxy => hadj c hc x hx y hy hxy) (covers_supp_syn ends T)
  rw [hsyn] at hM hcard
  have h3 := matching_le_interactions a adj hsymm X h2 Mt hM
  have h4 := sum_card_le_wt_syn a X
  have h5 : wt (syn a X) = (supp (syn a X)).card := rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

omit [LinearOrder I] in
/-- **Second bound of C12-R17.**  A column covers at most two vertices:
`⌈|s| / 2⌉ ≤ |T|`. -/
theorem half_syndrome_le {C : Type*} [DecidableEq C] (ends : C → Finset V) (T : Finset C)
    (hcol : ∀ c ∈ T, (ends c).card ≤ 2) : (wt (syn ends T) + 1) / 2 ≤ T.card := by
  have h1 := wt_syn_le_sum ends T
  have h2 : ∑ c ∈ T, (ends c).card ≤ ∑ _c ∈ T, 2 := Finset.sum_le_sum hcol
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

end Interaction


end QEDVerify.Code12

/-! # code13: Lee `P^75_{3,7}` (rules C13-R1 … C13-R25)

The mixed search and the pure V part are those of code12 (`QEDVerify.Code12`, section 6;
C13-R13 = `Code12.fibre_parity` with (H7) asserted at `13Pp:17`).  The pure-U search uses
`Code12.selector_cover_ker` / `Code12.listed_selector_cover` with the Reed–Solomon selector
space below, `Code12.Peels.shortKer_eq`, the enumerations of section 3 of `Code12`, and
two rules of its own: local selector spaces (C13-R24) and the coefficient bisection
(C13-R25).
-/

namespace QEDVerify.Code13

open Finset
open QEDVerify.Code08
open QEDVerify.Code11
open QEDVerify.Code12

/-! ## 1. The Reed–Solomon selector space (C13-R19)

`F = GF(16)`, `α` a primitive 15-th root of unity, `P(y) = Σ_{e ∈ Es} c e · y^e` (the
exponent 0 carries the coefficient `c₀ ∈ GF(2)` used at cutoff 24).  The times of the check
row are the pairs `(i, b)`, `i ∈ Z_15` and `b` one of five bit positions (time `5i + b` of
`Z_75`); `bits` maps a field element to its four coordinate bits followed by their parity,
a `GF(2)`-linear map.  The mask of `P` has the bits of `P(α^i)` at the times `(i, ·)`.
-/

section ReedSolomon

variable {F : Type*} [CommRing F]

/-- `P(y) = Σ_{e ∈ Es} c e · y^e`. -/
def rsEval (Es : Finset ℕ) (c : ℕ → F) (y : F) : F := ∑ e ∈ Es, c e * y ^ e

theorem rsEval_add (Es : Finset ℕ) (c c' : ℕ → F) (y : F) :
    rsEval Es (c + c') y = rsEval Es c y + rsEval Es c' y := by
  unfold rsEval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  show (c e + c' e) * y ^ e = c e * y ^ e + c' e * y ^ e
  ring

/-- Evaluating at `x·β` is evaluating the polynomial with coefficients `c e · β^e` at `x`:
with `β = α^{-k}`, "`rot_{5k}` replaces `P(α^i)` by `P(α^{i-k})`, i.e. `c_e` by
`c_e · α^{-ek}`". -/
theorem rsEval_mul (Es : Finset ℕ) (c : ℕ → F) (x β : F) :
    rsEval Es c (x * β) = rsEval Es (fun e => c e * β ^ e) x := by
  unfold rsEval
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem pow_val_add {N : ℕ} [NeZero N] (α : F) (hα : α ^ N = 1) (i j : ZMod N) :
    α ^ (i + j).val = α ^ i.val * α ^ j.val := by
  have h : ∀ m : ℕ, α ^ (m % N) = α ^ m := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hα, one_pow, one_mul]
  rw [ZMod.val_add, h, pow_add]

variable {N : ℕ} {B : Type*}

/-- The mask of the polynomial with coefficients `c`. -/
def rsMask (bits : F →+ (B → ZMod 2)) (α : F) (Es : Finset ℕ) (c : ℕ → F) :
    ZMod N × B → ZMod 2 :=
  fun t => bits (rsEval Es c (α ^ t.1.val)) t.2

/-- **The mask map is additive (C13-R19 (a), first half)**: the masks of an additive group
of coefficient vectors form a `GF(2)`-subspace (`rs_selector_space`). -/
theorem rsMask_add (bits : F →+ (B → ZMod 2)) (α : F) (Es : Finset ℕ) (c c' : ℕ → F) :
    rsMask (N := N) bits α Es (c + c') = rsMask bits α Es c + rsMask bits α Es c' := by
  funext t
  show bits (rsEval Es (c + c') (α ^ t.1.val)) t.2
    = bits (rsEval Es c (α ^ t.1.val)) t.2 + bits (rsEval Es c' (α ^ t.1.val)) t.2
  rw [rsEval_add, map_add]
  rfl

theorem rsMask_zero (bits : F →+ (B → ZMod 2)) (α : F) (Es : Finset ℕ) :
    rsMask (N := N) bits α Es 0 = 0 := by
  funext t
  show bits (rsEval Es 0 (α ^ t.1.val)) t.2 = 0
  have h : rsEval Es (0 : ℕ → F) (α ^ t.1.val) = 0 := by
    unfold rsEval
    apply Finset.sum_eq_zero
    intro e _
    show (0 : F) * (α ^ t.1.val) ^ e = 0
    rw [zero_mul]
  rw [h, map_zero]
  rfl

/-- **The selector space (C13-R19 (a)).**  The masks of the coefficient vectors of an
additive group `Coefs` are the elements of a subspace of `GF(2)^{times}`.  Its dimension
is a property of the concrete map; the program computes it and asserts that it exceeds
the cutoff (`13S:20–25`). -/
theorem rs_selector_space (bits : F →+ (B → ZMod 2)) (α : F) (Es : Finset ℕ)
    (Coefs : AddSubgroup (ℕ → F)) :
    ∃ S : Submodule (ZMod 2) (ZMod N × B → ZMod 2),
      ∀ m, m ∈ S ↔ ∃ c ∈ Coefs, m = rsMask bits α Es c := by
  refine ⟨{ carrier := {m | ∃ c ∈ Coefs, m = rsMask bits α Es c}
            add_mem' := ?_
            zero_mem' := ⟨0, Coefs.zero_mem, (rsMask_zero bits α Es).symm⟩
            smul_mem' := ?_ }, fun m => Iff.rfl⟩
  · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', Coefs.add_mem hc hc', (rsMask_add bits α Es c c').symm⟩
  · rintro a _ ⟨c, hc, rfl⟩
    rcases zmod2_cases a with h | h
    · exact ⟨0, Coefs.zero_mem, by rw [h, zero_smul, rsMask_zero]⟩
    · exact ⟨c, hc, by rw [h, one_smul]⟩

/-- **Rotation of a mask (C13-R19 (a), second half).**  Rotating the mask by `k` blocks of
five times (`rot_{5k}`: `(i, b) ↦ (i + k, b)`) is replacing the coefficients `c e` by
`c e · (α^{-k})^e`; it needs `α^15 = 1` (asserted at `13S:9`).  The coefficient of the
exponent 0 is unchanged. -/
theorem rsMask_rot [NeZero N] (bits : F →+ (B → ZMod 2)) (α : F) (hα : α ^ N = 1)
    (Es : Finset ℕ) (c : ℕ → F) (k : ZMod N) (t : ZMod N × B) :
    rsMask bits α Es c (t.1 - k, t.2)
      = rsMask bits α Es (fun e => c e * (α ^ (-k).val) ^ e) t := by
  show bits (rsEval Es c (α ^ (t.1 - k).val)) t.2
    = bits (rsEval Es (fun e => c e * (α ^ (-k).val) ^ e) (α ^ t.1.val)) t.2
  rw [← rsEval_mul, sub_eq_add_neg, pow_val_add α hα]

end ReedSolomon

/-- **Normal form of the coefficient vector (C13-R19 (a); `gen`, `13S:27–40`).**  In a
field, with `α ≠ 0`: every nonzero coefficient vector `(c e)` (listed in the order
`e = expo 0, expo 1, …`) has a rotation `k ∈ Z_N` after which its first nonzero
coefficient is the least — in any fixed linear order of the field elements, the program
uses the integer encoding — among all rotations of that coefficient.  `gen` lists exactly
the vectors whose first nonzero coefficient is the least of its orbit, with all values for
the later ones; so the list contains a rotation `rot_{5k}` of every nonzero mask.
(An instance of `Code12.exists_first_nonzero_least`.) -/
theorem rs_normal_form {F : Type*} [Field F] [LinearOrder F] {N n : ℕ} [NeZero N] (α : F)
    (hα0 : α ≠ 0) (expo : Fin n → ℕ) (c : Fin n → F) (hc : c ≠ 0) :
    ∃ k : ZMod N, ∃ e : Fin n,
      (∀ e', e' < e → c e' * (α ^ (-k).val) ^ expo e' = 0) ∧
      c e * (α ^ (-k).val) ^ expo e ≠ 0 ∧
      ∀ k' : ZMod N, c e * (α ^ (-k).val) ^ expo e ≤ c e * (α ^ (-k').val) ^ expo e := by
  refine exists_first_nonzero_least (Γ := ZMod N)
    (fun k e a => a * (α ^ (-k).val) ^ expo e) (fun k e a => ?_) c hc
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (pow_ne_zero _ hα0))
  · intro h
    rw [h, zero_mul]

/-! ## 2. Local selector spaces for a group of times (C13-R24) -/

section LocalSelectors

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Group selector (C13-R24).**  Split (part of) the live times of a check row into `g`
pairwise disjoint groups and give every group `G i` a selector space supported in `G i`
of dimension `> ⌊W/g⌋` (the program takes dimension `t + 1`, `t = ⌊W/g⌋`).  A set `x` of
coordinates with at most `W` occupied times lies in `Dom(s)` for a nonzero selector `s` of
one of the groups.  `exactResidual` recurses on `live ∩ Dom(s)` for every group and every
nonzero `s` of its space. -/
theorem group_selector {ι Cd : Type*} [Fintype Cd] [DecidableEq Cd] (inc : Cd → Finset R)
    (groups : Finset ι) (hg : groups.Nonempty) (G : ι → Finset R)
    (hdisj : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → Disjoint (G i) (G j))
    (SG : ι → Submodule (ZMod 2) (R → ZMod 2))
    (hsupp : ∀ i ∈ groups, ∀ s ∈ SG i, supp s ⊆ G i) {W : ℕ}
    (hdim : ∀ i ∈ groups, W / groups.card < Module.finrank (ZMod 2) (SG i))
    (x : Finset Cd) (hx : (occ inc x).card ≤ W) :
    ∃ i ∈ groups, ∃ s ∈ SG i, s ≠ 0 ∧ x ⊆ dom inc (supp s) := by
  obtain ⟨i, hi, hle⟩ := exists_group_few groups hg G hdisj (occ inc x) hx
  obtain ⟨s, hs, hs0, hvan⟩ :=
    exists_selector_avoiding (SG i) (occ inc x ∩ G i) (lt_of_le_of_lt hle (hdim i hi))
  refine ⟨i, hi, s, hs, hs0, subset_dom ?_⟩
  rw [Finset.disjoint_left]
  intro ρ hρ hρs
  exact (mem_supp.1 hρs) (hvan ρ (Finset.mem_inter.2 ⟨hρ, hsupp i hi s hs hρs⟩))

omit [Fintype R] [DecidableEq R] in
/-- **The local spaces have the required dimension (`LocalMaskBank::get`, `13A:5–22`).**
`d` generator rows that contain the `d` unit columns (row `i` has a 1 at position `u i`
and 0 at the positions `u j`, `j ≠ i`) span a space of dimension `d`, whatever the other
(random) columns are. -/
theorem finrank_span_unit_columns {d : ℕ} (gen : Fin d → R → ZMod 2) (u : Fin d → R)
    (hunit : ∀ i j, gen i (u j) = if i = j then 1 else 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range gen)) = d := by
  have hli : LinearIndependent (ZMod 2) gen := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrFun hg (u j)
    rw [Finset.sum_apply] at h1
    have h2 : ∑ i, (g i • gen i) (u j) = g j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · show g j • gen j (u j) = g j
        rw [hunit, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro i _ hij
        show g i • gen i (u j) = 0
        rw [hunit, ite_eq_right hij, smul_zero]
    rw [h2] at h1
    exact h1
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end LocalSelectors

/-! ## 3. Coefficient bisection with fixed-coordinate pruning (C13-R25 = N23) -/

/-- **Bisection pruning (C13-R25, N23).**  Every word of the coset `offset + span(ker)`
contains the coordinates of `offset` outside the supports of all vectors of `ker`.  If
there are more than `W` of them, the coset has no word of weight `≤ W`, and `finish`
(`13F:174–182`) may drop it.  Otherwise it splits on the last basis vector
(`Code12.mem_span_insert_zmod2`), and for at most 16 vectors walks the whole coset. -/
theorem bisection_prune {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (ker : Fin n → Q → ZMod 2) (offset : Q → ZMod 2) {W : ℕ}
    (hbig : W < ((supp offset).filter fun q => ∀ i, ker i q = 0).card) :
    ∀ z ∈ Submodule.span (ZMod 2) (Set.range ker), W < wt (offset + z) := by
  intro z hz
  have h := coset_fixed_coords ker (Finset.univ.filter fun q => ∀ i, ker i q = 0)
    (fun i q hq => (Finset.mem_filter.1 hq).2 i) offset hz
  have heq : supp offset ∩ (Finset.univ.filter fun q => ∀ i, ker i q = 0)
      = (supp offset).filter fun q => ∀ i, ker i q = 0 := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [heq] at h
  omega

end QEDVerify.Code13

/-! ## Axiom audit

Every line printed below must list only `propext`, `Classical.choice`, `Quot.sound`
(or a subset). -/

-- pure words: the cover theorem and its chain
#print axioms QEDVerify.Code11.excluded_of_cover
#print axioms QEDVerify.Code11.excluded_of_cover_all_translates
#print axioms QEDVerify.Code11.pure_excluded_of_cover
#print axioms QEDVerify.Code11.pure_excluded_of_cover_all_translates
#print axioms QEDVerify.Code11.cover_of_factor
#print axioms QEDVerify.Code11.searched_of_refinement
#print axioms QEDVerify.Code11.rows_eq_of_subset_of_card
-- code11
#print axioms QEDVerify.Code11.even_card_inter_of_degree_parity
#print axioms QEDVerify.Code11.even_wt_of_odd_degrees
#print axioms QEDVerify.Code11.excluded_succ_of_odd_degrees
#print axioms QEDVerify.Code11.occupied_rows_bound
#print axioms QEDVerify.Code11.occupied_rows_bound_ker
#print axioms QEDVerify.Code11.occ_card_le_half
#print axioms QEDVerify.Code11.occ_card_le_wt
#print axioms QEDVerify.Code11.subset_dom
#print axioms QEDVerify.Code11.subset_coordsIn
#print axioms QEDVerify.Code11.product_cover
#print axioms QEDVerify.Code11.plans_of_rotation_least
#print axioms QEDVerify.Code11.zmod_classes
#print axioms QEDVerify.Code11.code11_leaf_cover
#print axioms QEDVerify.Code11.pair_basis
#print axioms QEDVerify.Code11.pair_basis_unique
#print axioms QEDVerify.Code11.pair_basis_family
#print axioms QEDVerify.Code11.incremental_kernel_complete
#print axioms QEDVerify.Code11.least_event_mem_initial_step
#print axioms QEDVerify.Code11.isInitialStep_cntAfter
#print axioms QEDVerify.Code11.event_merge_step
#print axioms QEDVerify.Code11.tight_cell
#print axioms QEDVerify.Code11.unit_word_one
#print axioms QEDVerify.Code11.unit_word_two
#print axioms QEDVerify.Code11.floor_bump_parity
#print axioms QEDVerify.Code11.reach_bound
#print axioms QEDVerify.Code11.Pairing.replace
#print axioms QEDVerify.Code11.tjoin_pairing
#print axioms QEDVerify.Code11.pairing_floor
#print axioms QEDVerify.Code11.two_cell_pairing
#print axioms QEDVerify.Code11.pairUnion_of_even_fibres
#print axioms QEDVerify.Code11.odd_unit_word
#print axioms QEDVerify.Code11.odd_profile_split
#print axioms QEDVerify.Code11.heavy_two_singletons
#print axioms QEDVerify.Code11.two_least_rows
#print axioms QEDVerify.Code11.odd_rows_cases
#print axioms QEDVerify.Code11.second_least_le_three
#print axioms QEDVerify.Code11.shift_filter_bound
#print axioms QEDVerify.Code11.shift_base_cost
#print axioms QEDVerify.Code11.allowance_le_fifteen
#print axioms QEDVerify.Code11.lifted_product_comm
#print axioms QEDVerify.Code11.lifted_product_comm'
#print axioms QEDVerify.Code11.xCheck_degree_inl
#print axioms QEDVerify.Code11.xCheck_degree_inr
#print axioms QEDVerify.Code11.lee_even_weight
-- code12
#print axioms QEDVerify.Code12.finrank_le_annih_add_card
#print axioms QEDVerify.Code12.exists_selector_avoiding
#print axioms QEDVerify.Code12.exists_plane_avoiding
#print axioms QEDVerify.Code12.selector_cover_ker
#print axioms QEDVerify.Code12.dom_equivariant
#print axioms QEDVerify.Code12.listed_selector_cover
#print axioms QEDVerify.Code12.listed_selector_cover_ker
#print axioms QEDVerify.Code12.exists_first_nonzero_least
#print axioms QEDVerify.Code12.cyclic_summands_independent
#print axioms QEDVerify.Code12.summand_hypotheses
#print axioms QEDVerify.Code12.peel_step
#print axioms QEDVerify.Code12.Peels.shortKer_eq
#print axioms QEDVerify.Code12.IsInfoSet.expand
#print axioms QEDVerify.Code12.card_le_wt_of_infosets
#print axioms QEDVerify.Code12.exists_few_basis_vectors
#print axioms QEDVerify.Code12.exists_few_basis_vectors_seq
#print axioms QEDVerify.Code12.block_syndrome_zero
#print axioms QEDVerify.Code12.block_tset_syndrome_zero
#print axioms QEDVerify.Code12.meet_in_the_middle
#print axioms QEDVerify.Code12.coset_fixed_coords
#print axioms QEDVerify.Code12.mem_span_insert_zmod2
#print axioms QEDVerify.Code12.group_cover
#print axioms QEDVerify.Code12.mem_shortKer_of_supports
#print axioms QEDVerify.Code12.plane_rule
#print axioms QEDVerify.Code12.planes_exhaustive
#print axioms QEDVerify.Code12.fibre_parity
#print axioms QEDVerify.Code12.floor_sup_subsets
#print axioms QEDVerify.Code12.tag_mem_table_of_orbit
#print axioms QEDVerify.Code12.sum_card_le_wt_syn
#print axioms QEDVerify.Code12.matching_le_interactions
#print axioms QEDVerify.Code12.interaction_bound
#print axioms QEDVerify.Code12.half_syndrome_le
-- code13
#print axioms QEDVerify.Code13.rsMask_add
#print axioms QEDVerify.Code13.rs_selector_space
#print axioms QEDVerify.Code13.rsMask_rot
#print axioms QEDVerify.Code13.rs_normal_form
#print axioms QEDVerify.Code13.group_selector
#print axioms QEDVerify.Code13.finrank_span_unit_columns
#print axioms QEDVerify.Code13.bisection_prune
