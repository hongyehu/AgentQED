/-
Soundness of the verified checker `check01` (code1, code2: slices and cycles).

## Statement

`check01_sound`: for an input file `f`, a sector `sx` (`true` = X: syndrome rows `hz`,
stabilizer rows `hx`; `false` = Z: syndrome rows `hx`, stabilizer rows `hz`) and a cutoff `W`,
if `checkInput f sx = true` and `checkJob f W sx j = true` for every `j < numJobs f W sx`,
then every nontrivial logical operator of that sector has weight `> W`.  The commutation
hypothesis of `Sector.ofChecks` is not assumed: it is `check01_comm`, derived from
`checkInput`.  `check01_even` / `check01_sound_succ`: all zero-syndrome operators have even
weight, so for even `W` the bound is `d ≥ W + 2`.

`checkInput`, `numJobs`, `checkJob` are the functions of `Check01Def.lean` that the executable
`check01` evaluates (it computes `mkTables f sx` once and evaluates `inputOK` and `runJob` on
it; `checkJob f W sx j` is by definition `decide (runJob (mkTables f sx) W j < BIG)`).

## Structure of the proof

1. `Check01SoundIn`: `inputOK` gives `Facts` about the tables, the description of the kernel
   by the three labels (`kerChar`), `hx·hzᵀ = 0`, and soundness of `isStab`.
2. This file: if a logical of weight `≤ W` exists, take one of minimum weight, move it by a
   fibre shift (only if `step = 1`, i.e. only if the shift passed `shiftTest`) so that the
   least position of the support (two occupied slices) or of a shortest circuit of a circuit
   decomposition (three or more) is anchored, and read it in slice coordinates: this gives a
   configuration `BadA` or `BadB` (`exists_bad`).
3. `Check01SoundA.jobsA_bad`, `Check01SoundB.jobsB_bad`: such a configuration makes one job
   return `≥ BIG`, i.e. `checkJob = false`.
-/
import QEDVerify.Check01SoundIn
import QEDVerify.Check01SoundB

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QEDVerify.Check01

open Finset QEDVerify QEDVerify.Code01

/-! ### Transfer of fibre parities and circuits along an injective relabelling -/

section Transfer

variable {α β γ γ' : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq γ']

theorem fib_image_rel (f : α → γ) (f' : β → γ') (g : α → β) (hg : Function.Injective g)
    (hrel : ∀ e e', f' (g e) = f' (g e') ↔ f e = f e') (X : Finset α) (e₀ : α) :
    fib f' (X.image g) (f' (g e₀)) = fib f X (f e₀) := by
  unfold fib
  rw [Finset.filter_image, Finset.card_image_of_injective _ hg]
  congr 1
  apply Finset.filter_congr
  intro e _
  exact hrel e e₀

theorem fibEven_image_iff (f : α → γ) (f' : β → γ') (g : α → β) (hg : Function.Injective g)
    (hrel : ∀ e e', f' (g e) = f' (g e') ↔ f e = f e') (X : Finset α) :
    FibEven f' (X.image g) ↔ FibEven f X := by
  constructor
  · intro h y
    by_cases hy : ∃ e₀ ∈ X, f e₀ = y
    · obtain ⟨e₀, _, rfl⟩ := hy
      rw [← fib_image_rel f f' g hg hrel X e₀]; exact h _
    · have h0 : fib f X y = 0 := by
        by_contra hne
        exact hy (fib_pos_iff.1 (Nat.pos_of_ne_zero hne))
      rw [h0]; exact Even.zero
  · intro h y'
    by_cases hy : ∃ e₀ ∈ X, f' (g e₀) = y'
    · obtain ⟨e₀, _, rfl⟩ := hy
      rw [fib_image_rel f f' g hg hrel X e₀]; exact h _
    · have h0 : fib f' (X.image g) y' = 0 := by
        by_contra hne
        obtain ⟨b, hb, hb'⟩ := fib_pos_iff.1 (Nat.pos_of_ne_zero hne)
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 hb
        exact hy ⟨e₀, he₀, hb'⟩
      rw [h0]; exact Even.zero

end Transfer

theorem isCircuit_image {α β U V U' V' : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq U]
    [DecidableEq V] [DecidableEq U'] [DecidableEq V'] (fu : α → U) (fv : α → V) (fu' : β → U')
    (fv' : β → V') (g : α → β) (hg : Function.Injective g)
    (hu : ∀ e e', fu' (g e) = fu' (g e') ↔ fu e = fu e')
    (hv : ∀ e e', fv' (g e) = fv' (g e') ↔ fv e = fv e') {Y : Finset α}
    (hY : IsCircuit (fun e => (Sum.inl (fu e) : U ⊕ V)) (fun e => Sum.inr (fv e)) Y) :
    IsCircuit (fun e => (Sum.inl (fu' e) : U' ⊕ V')) (fun e => Sum.inr (fv' e)) (Y.image g) := by
  obtain ⟨hne, hev, hmin⟩ := hY
  obtain ⟨h1, h2⟩ := (isEvenSet_bipartite_iff _ _ _).1 hev
  refine ⟨hne.image g, (isEvenSet_bipartite_iff _ _ _).2
    ⟨(fibEven_image_iff fu fu' g hg hu Y).2 h1, (fibEven_image_iff fv fv' g hg hv Y).2 h2⟩, ?_⟩
  intro X' hX' hX'ne hX'ev
  obtain ⟨h3, h4⟩ := (isEvenSet_bipartite_iff _ _ _).1 hX'ev
  obtain ⟨X, hX⟩ : ∃ X, X = Y.filter (fun e => g e ∈ X') := ⟨_, rfl⟩
  have hXi : X.image g = X' := by
    ext b
    rw [hX]
    constructor
    · intro hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
      exact (Finset.mem_filter.1 he).2
    · intro hb
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (hX' hb)
      exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hb⟩, rfl⟩
  rw [← hXi] at h3 h4 hX'ne ⊢
  have h5 := hmin X (by rw [hX]; exact Finset.filter_subset _ _) (Finset.image_nonempty.1 hX'ne)
    ((isEvenSet_bipartite_iff _ _ _).2
      ⟨(fibEven_image_iff fu fu' g hg hu X).1 h3, (fibEven_image_iff fv fv' g hg hv X).1 h4⟩)
  rw [h5]

/-! ### The fibre shift on positions and vertices -/

theorem sh_div (T : Tabs) (hL : 0 < T.L) (p : ℕ) : T.sh p / T.L = p / T.L := by
  unfold Tabs.sh
  rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt (Nat.mod_lt _ hL), Nat.add_zero]

theorem sh_mod (T : Tabs) (hL : 0 < T.L) (p : ℕ) : T.sh p % T.L = (p % T.L + 1) % T.L := by
  unfold Tabs.sh
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]

theorem sh_inj (T : Tabs) (hL : 0 < T.L) {p p' : ℕ} (h : T.sh p = T.sh p') : p = p' := by
  have h1 : p / T.L = p' / T.L := by rw [← sh_div T hL p, h, sh_div T hL p']
  have h2 : (p % T.L + 1) % T.L = (p' % T.L + 1) % T.L := by
    rw [← sh_mod T hL p, h, sh_mod T hL p']
  have h3 : p % T.L % T.L = p' % T.L % T.L := Nat.ModEq.add_right_cancel' 1 h2
  rw [Nat.mod_mod, Nat.mod_mod] at h3
  rw [← Nat.div_add_mod p T.L, ← Nat.div_add_mod p' T.L, h1, h3]

theorem sh_lt (T : Tabs) (F : Facts T) {p : ℕ} (hp : p < T.P) : T.sh p < T.P := by
  have hL := F.Lpos
  have h1 : p / T.L < 64 := by rw [Nat.div_lt_iff_lt_mul hL, ← F.hP]; exact hp
  have h2 : p / T.L * T.L ≤ 63 * T.L := Nat.mul_le_mul_right _ (by omega)
  have h3 : (p % T.L + 1) % T.L < T.L := Nat.mod_lt _ hL
  unfold Tabs.sh
  rw [F.hP]
  omega

/-! ### Symmetries used for the anchor -/

section Rep

variable {f : CodeFile} {sx : Bool} {T : Tabs} (I : InFacts f sx T)

/-- Slice coordinates of a qubit. -/
def coord (T : Tabs) {N : ℕ} (e : Fin N) : ℕ × ℕ := (T.sl e.val, T.ps e.val)

include I

theorem coord_inj : Function.Injective (coord T : Fin f.n → ℕ × ℕ) := by
  intro e e' h
  have h1 : T.sl e.val = T.sl e'.val := congrArg Prod.fst h
  have h2 : T.ps e.val = T.ps e'.val := congrArg Prod.snd h
  apply Fin.ext
  rw [← I.facts.q_sl_ps _ (lt_n I e), ← I.facts.q_sl_ps _ (lt_n I e'), h1, h2]

/-- A qubit permutation that is a symmetry of the sector, keeps the slice of every qubit and
preserves the relations "same U-vertex", "same V-vertex". -/
structure Good (σ : Equiv.Perm (Fin f.n)) : Prop where
  aut : (Sector.ofChecks (chkRow f sx) (stbRow f sx) (comm_of_inFacts I)).IsAut σ
  sl : ∀ e, T.sl (σ e).val = T.sl e.val
  hu : ∀ e e', lu T (σ e) = lu T (σ e') ↔ lu T e = lu T e'
  hv : ∀ e e', lv T (σ e) = lv T (σ e') ↔ lv T e = lv T e'

theorem good_one : Good I (1 : Equiv.Perm (Fin f.n)) := by
  have hp : ∀ v : Fin f.n → ZMod 2, permute (1 : Equiv.Perm (Fin f.n)) v = v := fun v => by
    funext q; rfl
  exact ⟨⟨fun v => by rw [hp], fun v => by rw [hp]⟩, fun _ => rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩

theorem Good.mul {σ τ : Equiv.Perm (Fin f.n)} (hσ : Good I σ) (hτ : Good I τ) :
    Good I (σ * τ) := by
  refine ⟨isAut_of_symm_comp hσ.aut hτ.aut (fun q => rfl), fun e => ?_, fun e e' => ?_,
    fun e e' => ?_⟩
  · show T.sl (σ (τ e)).val = T.sl e.val
    rw [hσ.sl, hτ.sl]
  · exact (hσ.hu (τ e) (τ e')).trans (hτ.hu e e')
  · exact (hσ.hv (τ e) (τ e')).trans (hτ.hv e e')

theorem tau_lt (e : Fin f.n) : T.tau e.val < f.n := by
  have h := I.facts.q_lt _ (I.facts.sl_lt _ (lt_n I e)) _
    (sh_lt T I.facts (I.facts.ps_lt _ (lt_n I e)))
  rw [I.hn] at h
  exact h

theorem sl_tau (e : Fin f.n) : T.sl (T.tau e.val) = T.sl e.val :=
  I.facts.sl_q _ (I.facts.sl_lt _ (lt_n I e)) _ (sh_lt T I.facts (I.facts.ps_lt _ (lt_n I e)))

theorem ps_tau (e : Fin f.n) : T.ps (T.tau e.val) = T.sh (T.ps e.val) :=
  I.facts.ps_q _ (I.facts.sl_lt _ (lt_n I e)) _ (sh_lt T I.facts (I.facts.ps_lt _ (lt_n I e)))

omit I in
theorem getElem!_mem (A : Array (List ℕ)) (i : ℕ) (h : getElem! A i ≠ []) :
    getElem! A i ∈ A.toList := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at h ⊢
  have e : A[i]? = A.toList[i]? := by simp
  rw [e] at h ⊢
  cases hc : A.toList[i]? with
  | none => rw [hc] at h; exact absurd rfl h
  | some r =>
    obtain ⟨hi, hr⟩ := List.getElem?_eq_some_iff.1 hc
    show r ∈ A.toList
    rw [← hr]
    exact List.getElem_mem hi

/-- If the shift passed `shiftTest`, it is a symmetry in the sense of `Good`, it keeps the
block of every position and adds one to its fibre. -/
theorem exists_shift (hs : shiftTest T (stabs f sx) = true) :
    ∃ τ : Equiv.Perm (Fin f.n), Good I τ ∧ ∀ e, T.ps (τ e).val = T.sh (T.ps e.val) := by
  have hL := I.facts.Lpos
  unfold shiftTest at hs
  rw [Bool.and_eq_true, allLt_iff, List.all_eq_true] at hs
  obtain ⟨hs1, hs2⟩ := hs
  have hs1' : ∀ a < 8, ∀ p < T.P, T.u a (T.sh p) = T.sh (T.u a p) ∧
      T.v a (T.sh p) = T.sh (T.v a p) := by
    intro a ha p hp
    have h1 := (allLt_iff _ _).1 (hs1 a ha) p hp
    rw [Bool.and_eq_true] at h1
    exact ⟨beq_iff_eq.1 h1.1, beq_iff_eq.1 h1.2⟩
  obtain ⟨τf, hτf⟩ : ∃ τf : Fin f.n → Fin f.n, τf = fun e => ⟨T.tau e.val, tau_lt I e⟩ :=
    ⟨_, rfl⟩
  have hval : ∀ e, (τf e).val = T.tau e.val := fun e => by rw [hτf]
  have hinj : Function.Injective τf := by
    intro e e' h
    have h1 : T.tau e.val = T.tau e'.val := by rw [← hval, ← hval, h]
    have h2 : T.sl e.val = T.sl e'.val := by rw [← sl_tau I e, ← sl_tau I e', h1]
    have h3 : T.ps e.val = T.ps e'.val :=
      sh_inj T hL (by rw [← ps_tau I e, ← ps_tau I e', h1])
    apply Fin.ext
    rw [← I.facts.q_sl_ps _ (lt_n I e), ← I.facts.q_sl_ps _ (lt_n I e'), h2, h3]
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin f.n), ∀ e, τ e = τf e :=
    ⟨Equiv.ofBijective τf ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩, fun e => rfl⟩
  have hsl : ∀ e, T.sl (τ e).val = T.sl e.val := fun e => by rw [hτ, hval, sl_tau I e]
  have hps : ∀ e, T.ps (τ e).val = T.sh (T.ps e.val) := fun e => by rw [hτ, hval, ps_tau I e]
  have hlp : ∀ e e', lp T (τ e) = lp T (τ e') ↔ lp T e = lp T e' := by
    intro e e'
    show T.ps (τ e).val = T.ps (τ e').val ↔ T.ps e.val = T.ps e'.val
    rw [hps, hps]
    exact ⟨fun h => sh_inj T hL h, fun h => by rw [h]⟩
  have hlu' : ∀ e, lu T (τ e) = ((lu T e).1, T.sh (lu T e).2) := by
    intro e
    show (T.sl (τ e).val, T.u (T.sl (τ e).val) (T.ps (τ e).val)) =
      (T.sl e.val, T.sh (T.u (T.sl e.val) (T.ps e.val)))
    rw [hsl, hps, (hs1' _ (I.facts.sl_lt _ (lt_n I e)) _ (I.facts.ps_lt _ (lt_n I e))).1]
  have hlv' : ∀ e, lv T (τ e) = ((lv T e).1, T.sh (lv T e).2) := by
    intro e
    show (T.sl (τ e).val, T.v (T.sl (τ e).val) (T.ps (τ e).val)) =
      (T.sl e.val, T.sh (T.v (T.sl e.val) (T.ps e.val)))
    rw [hsl, hps, (hs1' _ (I.facts.sl_lt _ (lt_n I e)) _ (I.facts.ps_lt _ (lt_n I e))).2]
  have hlu : ∀ e e', lu T (τ e) = lu T (τ e') ↔ lu T e = lu T e' := by
    intro e e'
    rw [hlu', hlu']
    constructor
    · intro h
      exact Prod.ext (Prod.mk.inj h).1 (sh_inj T hL (Prod.mk.inj h).2)
    · intro h; rw [h]
  have hlv : ∀ e e', lv T (τ e) = lv T (τ e') ↔ lv T e = lv T e' := by
    intro e e'
    rw [hlv', hlv']
    constructor
    · intro h
      exact Prod.ext (Prod.mk.inj h).1 (sh_inj T hL (Prod.mk.inj h).2)
    · intro h; rw [h]
  -- stabilizer rows are mapped to stabilizer rows
  have hrows : ∀ k, ∃ k', (stbRow f sx k).map τ.toEmbedding = stbRow f sx k' := by
    intro k
    obtain ⟨g, hg⟩ : ∃ g, g = (stabs f sx).get k := ⟨_, rfl⟩
    have hgmem : g ∈ stabs f sx := by rw [hg]; exact List.get_mem _ _
    have hglt : ∀ x ∈ g, x < f.n := fun x hx => by
      rw [← I.hn]; exact (I.stabRows g hgmem).2.1 x hx
    have hmap : (stbRow f sx k).map τ.toEmbedding = rowSet f.n (g.map T.tau) := by
      ext e
      show e ∈ (rowSet f.n ((stabs f sx).get k)).map τ.toEmbedding ↔ _
      rw [← hg, Finset.mem_map, mem_rowSet, List.mem_map]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        refine ⟨e₀.val, mem_rowSet.1 he₀, ?_⟩
        show T.tau e₀.val = (τ e₀).val
        rw [hτ, hval]
      · rintro ⟨x, hx, hxe⟩
        refine ⟨⟨x, hglt x hx⟩, mem_rowSet.2 hx, ?_⟩
        apply Fin.ext
        show (τ ⟨x, hglt x hx⟩).val = e.val
        rw [hτ, hval, ← hxe]
    have h2 := hs2 g hgmem
    cases hc : g.map T.tau with
    | nil =>
      refine ⟨k, ?_⟩
      rw [hmap, hc]
      have hgnil : g = [] := List.map_eq_nil_iff.1 hc
      show rowSet f.n [] = rowSet f.n ((stabs f sx).get k)
      rw [← hg, hgnil]
    | cons x rest =>
      rw [hc] at h2
      simp only [List.any_eq_true] at h2
      obtain ⟨i, _, hsame⟩ := h2
      unfold sameSet at hsame
      rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hsame
      have hx : x ∈ T.stabRow i := List.contains_iff_mem.1 (hsame.2 x List.mem_cons_self)
      have hne : getElem! T.stabA i ≠ [] := by
        intro h
        have hx' : x ∈ getElem! T.stabA i := hx
        rw [h] at hx'
        simp at hx'
      have hmem := getElem!_mem T.stabA i hne
      rw [I.stabA] at hmem
      obtain ⟨k', hk'⟩ := List.get_of_mem hmem
      refine ⟨k', ?_⟩
      rw [hmap, hc]
      show rowSet f.n (x :: rest) = rowSet f.n ((stabs f sx).get k')
      rw [hk']
      ext e
      rw [mem_rowSet, mem_rowSet]
      exact ⟨fun h => List.contains_iff_mem.1 (hsame.2 _ h),
        fun h => List.contains_iff_mem.1 (hsame.1 _ h)⟩
  refine ⟨τ, ⟨⟨fun v => ?_, mem_rowSpace_permute_iff τ (stbRow f sx) hrows⟩, hsl, hlu, hlv⟩, hps⟩
  show permute τ v ∈ kerOf (chkRow f sx) ↔ v ∈ kerOf (chkRow f sx)
  rw [kerChar I, kerChar I, supp_permute, fibEven_map_iff (lp T) τ hlp,
    fibEven_map_iff (lu T) τ hlu, fibEven_map_iff (lv T) τ hlv]

/-- **The anchor.**  Every nonempty set of qubits can be moved by a symmetry so that its least
position has fibre `< step`. -/
theorem anchor (X : Finset (Fin f.n)) (hne : X.Nonempty) :
    ∃ σ : Equiv.Perm (Fin f.n), Good I σ ∧ ∃ m ∈ X, T.ps (σ m).val % T.L < T.step ∧
      ∀ e ∈ X, T.ps (σ m).val ≤ T.ps (σ e).val := by
  have hL := I.facts.Lpos
  obtain ⟨m, hm, hmin⟩ := X.exists_min_image (fun e => T.ps e.val) hne
  by_cases hs : T.step = 1
  · obtain ⟨τ, hτ, hps⟩ := exists_shift I (I.shift hs)
    have key : ∀ (d : ℕ) (σ₀ : Equiv.Perm (Fin f.n)), Good I σ₀ →
        (∀ e ∈ X, T.ps (σ₀ m).val / T.L ≤ T.ps (σ₀ e).val / T.L) →
        (T.ps (σ₀ m).val % T.L + d) % T.L = 0 →
        ∃ σ : Equiv.Perm (Fin f.n), Good I σ ∧ T.ps (σ m).val % T.L = 0 ∧
          ∀ e ∈ X, T.ps (σ m).val ≤ T.ps (σ e).val := by
      intro d
      induction d with
      | zero =>
        intro σ₀ hσ₀ hblk hfib
        rw [Nat.add_zero, Nat.mod_mod] at hfib
        refine ⟨σ₀, hσ₀, hfib, fun e he => ?_⟩
        have h1 := Nat.div_add_mod (T.ps (σ₀ m).val) T.L
        have h2 := Nat.div_add_mod (T.ps (σ₀ e).val) T.L
        have h3 := Nat.mul_le_mul_left T.L (hblk e he)
        omega
      | succ d ih =>
        intro σ₀ hσ₀ hblk hfib
        apply ih (τ * σ₀) (hτ.mul I hσ₀)
        · intro e he
          show T.ps (τ (σ₀ m)).val / T.L ≤ T.ps (τ (σ₀ e)).val / T.L
          rw [hps, hps, sh_div T hL, sh_div T hL]
          exact hblk e he
        · show (T.ps (τ (σ₀ m)).val % T.L + d) % T.L = 0
          rw [hps, sh_mod T hL, Nat.mod_add_mod]
          rw [← hfib]
          congr 1
          omega
    obtain ⟨σ, hσ, h1, h2⟩ := key (T.L - T.ps m.val % T.L) 1 (good_one I)
      (fun e he => Nat.div_le_div_right (hmin e he))
      (by
        have h3 : T.ps m.val % T.L < T.L := Nat.mod_lt _ hL
        have h4 : T.ps ((1 : Equiv.Perm (Fin f.n)) m).val % T.L + (T.L - T.ps m.val % T.L) = T.L := by
          show T.ps m.val % T.L + (T.L - T.ps m.val % T.L) = T.L
          omega
        rw [h4, Nat.mod_self])
    exact ⟨σ, hσ, m, hm, by rw [h1, hs]; exact Nat.one_pos, h2⟩
  · have hsL : T.step = T.L := by
      rcases I.facts.hstep with h | h
      · exact absurd h hs
      · exact h
    refine ⟨1, good_one I, m, hm, ?_, fun e he => hmin e he⟩
    rw [hsL]
    exact Nat.mod_lt _ hL

/-! ### A minimum logical in slice coordinates -/

theorem mem_qset_image (X : Finset (Fin f.n)) (x : ℕ) :
    x ∈ qset T (X.image (coord T)) ↔ ∃ y ∈ X, y.val = x := by
  rw [mem_qset]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
    refine ⟨y, hy, ?_⟩
    rw [← h]
    exact (I.facts.q_sl_ps _ (lt_n I y)).symm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨coord T y, Finset.mem_image_of_mem _ hy, I.facts.q_sl_ps _ (lt_n I y)⟩

theorem minSupp_of (hT : T.basis = mkBasis f.n (stabs f sx)) {W : ℕ} {w : Fin f.n → ZMod 2}
    (hw : (Sector.ofChecks (chkRow f sx) (stbRow f sx) (comm_of_inFacts I)).IsMinLogical w)
    (hW : wt w ≤ W) : MinSupp T W ((supp w).image (coord T)) := by
  have hinj := coord_inj I
  have tP : ∀ X : Finset (Fin f.n), PosEven (X.image (coord T)) ↔ FibEven (lp T) X :=
    fun X => fibEven_image_iff (lp T) Prod.snd (coord T) hinj (fun _ _ => Iff.rfl) X
  have tU : ∀ X : Finset (Fin f.n), FibEven (vtx T.u) (X.image (coord T)) ↔ FibEven (lu T) X :=
    fun X => fibEven_image_iff (lu T) (vtx T.u) (coord T) hinj (fun _ _ => Iff.rfl) X
  have tV : ∀ X : Finset (Fin f.n), FibEven (vtx T.v) (X.image (coord T)) ↔ FibEven (lv T) X :=
    fun X => fibEven_image_iff (lv T) (vtx T.v) (coord T) hinj (fun _ _ => Iff.rfl) X
  have hK : w ∈ kerOf (chkRow f sx) := hw.1.1
  obtain ⟨k1, k2, k3⟩ := (kerChar I w).1 hK
  have hne : (supp w).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hw.1.ne_zero (eq_zero_of_supp_eq_empty h0)
  refine ⟨?_, hne.image _, (tP _).2 k1, (tU _).2 k2, (tV _).2 k3, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 he
    exact ⟨I.facts.sl_lt _ (lt_n I y), I.facts.ps_lt _ (lt_n I y)⟩
  · rw [Finset.card_image_of_injective _ hinj]; exact hW
  · intro X hX hXne hXp hXu hXv
    obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = (supp w).filter (fun e => coord T e ∈ X) := ⟨_, rfl⟩
    have hXi : X₀.image (coord T) = X := by
      ext b
      rw [hX₀]
      constructor
      · intro hb
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb
        exact (Finset.mem_filter.1 he).2
      · intro hb
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (hX hb)
        exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hb⟩, rfl⟩
    rw [← hXi] at hXp hXu hXv hXne ⊢
    have hmem : indicator X₀ ∈ kerOf (chkRow f sx) := by
      rw [kerChar I, supp_indicator]
      exact ⟨(tP _).1 hXp, (tU _).1 hXu, (tV _).1 hXv⟩
    have hsub : supp (indicator X₀) ⊆ supp w := by
      rw [supp_indicator, hX₀]; exact Finset.filter_subset _ _
    rcases hw.eq_zero_or_eq_of_supp_subset hmem hsub with h | h
    · have h1 : X₀ = ∅ := by rw [← supp_indicator X₀, h, supp_zero]
      rw [h1] at hXne
      simp at hXne
    · have h1 : X₀ = supp w := by rw [← supp_indicator X₀, h]
      rw [h1]
  · intro i
    by_cases hrow : getElem! T.stabA i = []
    · have e1 : T.stabRow i = [] := hrow
      rw [e1]; simp
    · have hmem := getElem!_mem T.stabA i hrow
      rw [I.stabA] at hmem
      obtain ⟨k, hk⟩ := List.get_of_mem hmem
      obtain ⟨r1, r2, _⟩ := I.stabRows _ hmem
      have r2' : ∀ x ∈ getElem! T.stabA i, x < f.n := fun x hx => by rw [← I.hn]; exact r2 x hx
      have hg : indicator (stbRow f sx k) ∈
          (Sector.ofChecks (chkRow f sx) (stbRow f sx) (comm_of_inFacts I)).S :=
        Submodule.subset_span ⟨k, rfl⟩
      have h1 := hw.two_mul_inter_le hg
      have e2 : stbRow f sx k = rowSet f.n (getElem! T.stabA i) := by
        show rowSet f.n ((stabs f sx).get k) = _
        rw [hk]
      rw [supp_indicator, e2] at h1
      have h2 : wt (indicator (rowSet f.n (getElem! T.stabA i))) = (getElem! T.stabA i).length := by
        unfold wt
        rw [supp_indicator, card_rowSet r1 r2']
      rw [h2] at h1
      show 2 * (getElem! T.stabA i).countP _ ≤ (getElem! T.stabA i).length
      refine le_trans (Nat.mul_le_mul_left 2 ?_) h1
      rw [countP_eq_card _ _ r1, ← Finset.card_map Fin.valEmbedding]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y, hy, rfl⟩ := (mem_qset_image I _ x).1 (of_decide_eq_true hx2)
      exact Finset.mem_map.2 ⟨y, Finset.mem_inter.2 ⟨hy, mem_rowSet.2 (List.mem_toFinset.1 hx1)⟩, rfl⟩
  · intro qs hqs
    rw [Bool.eq_false_iff]
    intro hst
    have h1 := isStab_sound hT hst
    have h2 : rowSet f.n qs = supp w := by
      ext y
      rw [mem_rowSet, hqs, mem_qset_image I]
      constructor
      · rintro ⟨y', hy', h3⟩
        have h4 : y' = y := Fin.ext h3
        rw [← h4]; exact hy'
      · intro hy; exact ⟨y, hy, rfl⟩
    have h3 : indicator (rowSet f.n qs) = w := eq_of_supp_eq (by rw [supp_indicator, h2])
    rw [h3] at h1
    exact hw.1.2 h1

/-- A circuit of the union of the slice graphs (edges = qubits) lies in one slice. -/
theorem circuit_one_slice {Y : Finset (Fin f.n)}
    (hY : IsCircuit (fun e => (Sum.inl (lu T e) : (ℕ × ℕ) ⊕ (ℕ × ℕ))) (fun e => Sum.inr (lv T e)) Y) :
    ∃ a, ∀ y ∈ Y, T.sl y.val = a := by
  obtain ⟨y₀, hy₀⟩ := hY.1
  refine ⟨T.sl y₀.val, ?_⟩
  obtain ⟨hu, hv⟩ := (isEvenSet_bipartite_iff _ _ _).1 hY.2.1
  have hfil : ∀ {β : Type} [DecidableEq β] (lab : Fin f.n → ℕ × β),
      (∀ e, (lab e).1 = T.sl e.val) → FibEven lab Y →
      FibEven lab (Y.filter fun e => T.sl e.val = T.sl y₀.val) := by
    intro β _ lab hlab hev z
    by_cases hz : z.1 = T.sl y₀.val
    · have h1 : (Y.filter fun e => T.sl e.val = T.sl y₀.val).filter (fun e => lab e = z)
          = Y.filter (fun e => lab e = z) := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          rw [← hlab e, h3, hz]
      unfold fib
      rw [h1]
      exact hev z
    · have h1 : (Y.filter fun e => T.sl e.val = T.sl y₀.val).filter (fun e => lab e = z) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 he
        have h2 := (Finset.mem_filter.1 h1).2
        apply hz
        rw [← h3, hlab e, h2]
      unfold fib
      rw [h1]
      simp
  have hX := hY.2.2 (Y.filter fun e => T.sl e.val = T.sl y₀.val) (Finset.filter_subset _ _)
    ⟨y₀, Finset.mem_filter.2 ⟨hy₀, rfl⟩⟩
    ((isEvenSet_bipartite_iff _ _ _).2 ⟨hfil (lu T) (fun _ => rfl) hu, hfil (lv T) (fun _ => rfl) hv⟩)
  intro y hy
  rw [← hX] at hy
  exact (Finset.mem_filter.1 hy).2

/-- **The configuration to exclude.**  If a logical of weight `≤ W` exists, there is a support
in slice coordinates of kind `BadA` or `BadB`. -/
theorem exists_bad (hT : T.basis = mkBasis f.n (stabs f sx)) {W : ℕ}
    (h : ∃ v, (Sector.ofChecks (chkRow f sx) (stbRow f sx) (comm_of_inFacts I)).IsLogical v ∧
      wt v ≤ W) : ∃ S, BadA T W S ∨ BadB T W S := by
  obtain ⟨Sec, hSec⟩ : ∃ Sec, Sec = Sector.ofChecks (chkRow f sx) (stbRow f sx)
    (comm_of_inFacts I) := ⟨_, rfl⟩
  rw [← hSec] at h
  obtain ⟨v, hv, hvW⟩ := h
  obtain ⟨w₀, hw₀'⟩ := Sector.exists_isCostMin (C := Sec) (wt : (Fin f.n → ZMod 2) → ℕ) ⟨v, hv⟩
  have hw₀ : Sec.IsMinLogical w₀ := hw₀'
  have hW₀ : wt w₀ ≤ W := (hw₀.2 v hv).trans hvW
  have hinj := coord_inj I
  have hne₀ : (supp w₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hw₀.1.ne_zero (eq_zero_of_supp_eq_empty h0)
  -- what a symmetry does
  have moved : ∀ σ : Equiv.Perm (Fin f.n), Good I σ →
      MinSupp T W ((supp w₀).image fun e => coord T (σ e)) ∧
      ∀ e ∈ (supp w₀).image (fun e => coord T (σ e)), ∃ e₀ ∈ supp w₀, e.1 = T.sl e₀.val := by
    intro σ hσ
    have h1 : Sec.IsMinLogical (permute σ w₀) := by
      rw [hSec] at hw₀ ⊢
      exact Sector.IsCostMin.permute (cost := wt) hσ.aut (wt_permute _) hw₀
    have h2 := minSupp_of I hT (W := W) (by rw [hSec] at h1; exact h1)
      (by rw [wt_permute]; exact hW₀)
    have h3 : (supp (permute σ w₀)).image (coord T) = (supp w₀).image fun e => coord T (σ e) := by
      rw [supp_permute, Finset.map_eq_image, Finset.image_image]
      rfl
    rw [h3] at h2
    refine ⟨h2, fun e he => ?_⟩
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
    exact ⟨e₀, he₀, hσ.sl e₀⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = (supp w₀).image (fun e => T.sl e.val) := ⟨_, rfl⟩
  have hA2 : 2 ≤ A₀.card := by
    obtain ⟨hM, _⟩ := moved 1 (good_one I)
    obtain ⟨a, a', p, hne', h1, h2⟩ := exists_two_slices hM.pos hM.ne
    obtain ⟨e₁, he₁, h3⟩ := Finset.mem_image.1 h1
    obtain ⟨e₂, he₂, h4⟩ := Finset.mem_image.1 h2
    have h5 : a ∈ A₀ := by
      rw [hA₀]; exact Finset.mem_image.2 ⟨e₁, he₁, congrArg Prod.fst h3⟩
    have h6 : a' ∈ A₀ := by
      rw [hA₀]; exact Finset.mem_image.2 ⟨e₂, he₂, congrArg Prod.fst h4⟩
    have : 1 < A₀.card := Finset.one_lt_card.2 ⟨a, h5, a', h6, hne'⟩
    omega
  have hA8 : ∀ a ∈ A₀, a < 8 := by
    intro a ha
    rw [hA₀] at ha
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 ha
    exact I.facts.sl_lt _ (lt_n I e)
  by_cases hcase : A₀.card = 2
  · -- two occupied slices
    obtain ⟨σ, hσ, m, hm, hanch, hmin⟩ := anchor I (supp w₀) hne₀
    obtain ⟨hM, hsl⟩ := moved σ hσ
    obtain ⟨x, y, hxy, hAxy⟩ := Finset.card_eq_two.1 hcase
    have hx : x ∈ A₀ := by rw [hAxy]; simp
    have hy : y ∈ A₀ := by rw [hAxy]; simp
    have hocc : ∀ e ∈ (supp w₀).image (fun e => coord T (σ e)), e.1 = x ∨ e.1 = y := by
      intro e he
      obtain ⟨e₀, he₀, h1⟩ := hsl e he
      have h2 : e.1 ∈ A₀ := by rw [hA₀, h1]; exact Finset.mem_image_of_mem _ he₀
      rw [hAxy] at h2
      simpa using h2
    refine ⟨_, Or.inl ⟨hM, ?_⟩⟩
    have hanchor : (∃ a', (a', T.ps (σ m).val) ∈ (supp w₀).image fun e => coord T (σ e)) ∧
        (∀ e ∈ (supp w₀).image fun e => coord T (σ e), T.ps (σ m).val ≤ e.2) :=
      ⟨⟨T.sl (σ m).val, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩, fun e he => by
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
        exact hmin e₀ he₀⟩
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, T.ps (σ m).val, hlt, hA8 y hy, hocc, hanchor.1, hanchor.2, hanch⟩
    · exact ⟨y, x, T.ps (σ m).val, hlt, hA8 x hx, fun e he => (hocc e he).symm, hanchor.1,
        hanchor.2, hanch⟩
  · -- three or more: decompose into circuits, anchor a shortest one
    obtain ⟨_, k2, k3⟩ := (kerChar I w₀).1 (by rw [hSec] at hw₀; exact hw₀.1.1)
    obtain ⟨D₀, hD1, hD2, hD3⟩ := veblen
      (e₁ := fun e : Fin f.n => (Sum.inl (lu T e) : (ℕ × ℕ) ⊕ (ℕ × ℕ)))
      (e₂ := fun e : Fin f.n => Sum.inr (lv T e)) (supp w₀)
      ((isEvenSet_bipartite_iff _ _ _).2 ⟨k2, k3⟩)
    have hD₀ne : D₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [Finset.biUnion_empty] at hD2
      exact hne₀.ne_empty hD2.symm
    obtain ⟨C₀, hC₀, hC₀min⟩ := D₀.exists_min_image (fun X => X.card) hD₀ne
    obtain ⟨σ, hσ, m, hm, hanch, hmin⟩ := anchor I C₀ (hD3 C₀ hC₀).1
    obtain ⟨hM, hsl⟩ := moved σ hσ
    obtain ⟨g, hg⟩ : ∃ g : Fin f.n → ℕ × ℕ, g = fun e => coord T (σ e) := ⟨_, rfl⟩
    have hginj : Function.Injective g := by
      rw [hg]; exact fun e e' h => σ.injective (hinj h)
    rw [← hg] at hM hsl
    have hsimple : ∀ p q : Fin f.n, lu T p = lu T q → lv T p = lv T q → p = q := by
      intro p q h1 h2
      have h3 : T.sl p.val = T.sl q.val := congrArg Prod.fst h1
      have h4 : T.u (T.sl p.val) (T.ps p.val) = T.u (T.sl q.val) (T.ps q.val) := congrArg Prod.snd h1
      have h5 : T.v (T.sl p.val) (T.ps p.val) = T.v (T.sl q.val) (T.ps q.val) := congrArg Prod.snd h2
      rw [← h3] at h4 h5
      have h6 := I.facts.simple _ (I.facts.sl_lt _ (lt_n I p)) _ (I.facts.ps_lt _ (lt_n I p)) _
        (I.facts.ps_lt _ (lt_n I q)) h4 h5
      apply Fin.ext
      rw [← I.facts.q_sl_ps _ (lt_n I p), ← I.facts.q_sl_ps _ (lt_n I q), h3, h6]
    have hunion : (D₀.image fun Y => Y.image g).biUnion id = (supp w₀).image g := by
      rw [← hD2]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, id]
      constructor
      · rintro ⟨_, ⟨Y, hY, rfl⟩, hx⟩
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨e, ⟨Y, hY, he⟩, rfl⟩
      · rintro ⟨e, ⟨Y, hY, he⟩, rfl⟩
        exact ⟨_, ⟨Y, hY, rfl⟩, Finset.mem_image.2 ⟨e, he, rfl⟩⟩
    have hdisj : ((D₀.image fun Y => Y.image g : Finset (Finset (ℕ × ℕ))) :
        Set (Finset (ℕ × ℕ))).PairwiseDisjoint id := by
      intro X₁ h₁ X₂ h₂ hne12
      obtain ⟨Y₁, hY₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₁)
      obtain ⟨Y₂, hY₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₂)
      have hne' : Y₁ ≠ Y₂ := fun h => hne12 (by rw [h])
      exact (Finset.disjoint_image hginj).2 (hD1 (Finset.mem_coe.2 hY₁) (Finset.mem_coe.2 hY₂) hne')
    have hprops : ∀ X ∈ D₀.image fun Y => Y.image g, IsSliceCircuit T.u T.v X ∧
        (∃ a, ∀ e ∈ X, e.1 = a) ∧ 4 ≤ X.card ∧ Even X.card := by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
      have hYc := hD3 Y hY
      obtain ⟨hYu, hYv⟩ := (isEvenSet_bipartite_iff _ _ _).1 hYc.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hg]
        exact isCircuit_image (lu T) (lv T) (vtx T.u) (vtx T.v) (fun e => coord T (σ e))
          (by rw [← hg]; exact hginj) (fun e e' => hσ.hu e e') (fun e e' => hσ.hv e e') hYc
      · obtain ⟨a, ha⟩ := circuit_one_slice I hYc
        refine ⟨a, fun e he => ?_⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
        rw [hg]
        show T.sl (σ y).val = a
        rw [hσ.sl, ha y hy]
      · rw [Finset.card_image_of_injective _ hginj]
        exact four_le_card_of_even (lu T) (lv T) hsimple hYu hYv hYc.1
      · rw [Finset.card_image_of_injective _ hginj]
        exact even_card_of_fibEven hYu
    have hk : ∀ X ∈ D₀.image fun Y => Y.image g, (C₀.image g).card ≤ X.card := by
      intro X hX
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
      rw [Finset.card_image_of_injective _ hginj, Finset.card_image_of_injective _ hginj]
      exact hC₀min Y hY
    have hslices : 3 ≤ (((D₀.image fun Y => Y.image g).biUnion id).image Prod.fst).card := by
      have h1 : ((D₀.image fun Y => Y.image g).biUnion id).image Prod.fst = A₀ := by
        rw [hunion, hA₀, Finset.image_image]
        apply Finset.image_congr
        intro e _
        rw [hg]
        exact hσ.sl e
      rw [h1]
      omega
    have hk3 := shortest_le_third (W := W) hdisj (fun X hX => (hprops X hX).2.1) hslices
      (by rw [hunion]; exact hM.card) hk
    refine ⟨_, Or.inr ⟨hM, D₀.image fun Y => Y.image g, C₀.image g, T.sl (σ m).val,
      T.ps (σ m).val, hdisj, hunion, hprops, Finset.mem_image_of_mem _ hC₀, hk, hk3, ?_, ?_, hanch⟩⟩
    · rw [hg]; exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    · intro e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
      rw [hg]
      exact hmin y hy

end Rep

/-! ### The theorems -/

/-- `hx · hzᵀ = 0` for the file, from the input check. -/
theorem check01_comm (f : CodeFile) (sx : Bool) (hin : checkInput f sx = true)
    (i : Fin (checks f sx).length) (k : Fin (stabs f sx).length) :
    parityOn (chkRow f sx i) (indicator (stbRow f sx k)) = 0 :=
  comm_of_inFacts (InFacts.of_inputOK hin) i k

/-- **Soundness of the checker.**  If the input check and every job return `true`, the sector
has no nontrivial logical operator of weight `≤ W`. -/
theorem check01_sound (f : CodeFile) (W : ℕ) (sx : Bool) (hin : checkInput f sx = true)
    (hjobs : ∀ j < numJobs f W sx, checkJob f W sx j = true) :
    ∀ v, (Sector.ofChecks (chkRow f sx) (stbRow f sx) (check01_comm f sx hin)).IsLogical v →
      W < wt v := by
  intro v hv
  by_contra hle
  have I : InFacts f sx (mkTables f sx) := InFacts.of_inputOK hin
  obtain ⟨S, hS⟩ := exists_bad I rfl (W := W) ⟨v, hv, by omega⟩
  have hbad : ∃ j < numJobsT (mkTables f sx) W, BIG ≤ runJob (mkTables f sx) W j := by
    rcases hS with h | h
    · exact jobsA_bad _ I.facts W S h
    · exact jobsB_bad _ I.facts W S h
  obtain ⟨j, hj, hbig⟩ := hbad
  have h1 := hjobs j hj
  unfold checkJob at h1
  have h2 := of_decide_eq_true h1
  omega

/-- Every zero-syndrome operator of the sector has even weight. -/
theorem check01_even (f : CodeFile) (sx : Bool) (hin : checkInput f sx = true)
    (v : Fin f.n → ZMod 2) (hv : v ∈ kerOf (chkRow f sx)) : Even (wt v) :=
  even_card_of_fibEven ((kerChar (InFacts.of_inputOK hin) v).1 hv).1

/-- With even weights, excluding all logicals through an even `W` gives `d ≥ W + 2`. -/
theorem check01_sound_succ (f : CodeFile) (W : ℕ) (sx : Bool) (hW : Even W)
    (hin : checkInput f sx = true) (hjobs : ∀ j < numJobs f W sx, checkJob f W sx j = true) :
    ∀ v, (Sector.ofChecks (chkRow f sx) (stbRow f sx) (check01_comm f sx hin)).IsLogical v →
      W + 2 ≤ wt v := by
  intro v hv
  have h1 := check01_sound f W sx hin hjobs v hv
  have h2 := check01_even f sx hin v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify.Check01

/-! ## Axiom audit -/

#print axioms QEDVerify.Check01.check01_comm
#print axioms QEDVerify.Check01.check01_sound
#print axioms QEDVerify.Check01.check01_even
#print axioms QEDVerify.Check01.check01_sound_succ
