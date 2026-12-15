/-
Verified checker for code11–code13: the cover search finds every light kernel word of a slice.

* `peel_sound`: peeling keeps every kernel word inside the domain (C12-R22).
* `domSel_sound`: erasing the rows of a selector that avoids the rows met by a word keeps it.
* `kcertD_decomp`: a certificate that passes `chkCertD` describes the shortened kernel: a kernel
  word inside the domain is the sum of the basis vectors at its free positions (C12-R23).
* `cover_step`: a plan that passes `planOK` has, for every kernel word of weight `≤ W`, a group
  and a nonzero combination of its masks that avoids every row met by the word (occupied rows,
  C12-R19; selector cover by pigeonhole, C12-R20, C13-R24).
* `exhaust_compl`: the recursive search reaches every such word.
-/
import QEDVerify.Check08v2Search
import QEDVerify.Check11Def

namespace QEDVerify.Check11

open QEDVerify QEDVerify.Check08 QEDVerify.Check08v2
open QEDVerify.Check08.Bridge (bz bz_xor bz_inj)

/-! ### Masks -/

theorem bz_eq_ite (p : Bool) : bz p = if p = true then 1 else 0 := by
  cases p <;> rfl

theorem bz_mul_bz (p q : Bool) : bz p * bz q = if (p = true ∧ q = true) then 1 else 0 := by
  cases p <;> cases q <;> simp [bz_eq_ite]

theorem bz_eq_zero {p : Bool} (h : bz p = 0) : p = false := by
  cases p
  · rfl
  · exact absurd h (by decide)

theorem clr_testBit (D m l : ℕ) : (clr D m).testBit l = (D.testBit l && !m.testBit l) := by
  unfold clr
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases D.testBit l <;> cases m.testBit l <;> rfl

theorem xorselAux_eq (c : ℕ) : ∀ (bs : List ℕ) (i acc : ℕ),
    xorselAux bs c i acc = xorSelL bs (fun j => c.testBit j) i acc := by
  intro bs
  induction bs with
  | nil => intro i acc; rfl
  | cons b bs ih =>
    intro i acc
    simp only [xorselAux, xorSelL]
    exact ih _ _

theorem xorsel_bit (bs : List ℕ) (c x : ℕ) :
    bz ((xorsel bs c).testBit x) =
      ∑ j ∈ Finset.range bs.length, bz (c.testBit j) * bz ((bs.getD j 0).testBit x) := by
  unfold xorsel
  rw [xorselAux_eq, xorSelL_bit, Nat.zero_testBit, bz_false, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.zero_add]

theorem xorsel_xor (bs : List ℕ) (c1 c2 : ℕ) :
    xorsel bs (c1 ^^^ c2) = xorsel bs c1 ^^^ xorsel bs c2 := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply bz_inj
  rw [Nat.testBit_xor, bz_xor, xorsel_bit, xorsel_bit, xorsel_bit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.testBit_xor, bz_xor, add_mul]

theorem orAll_testBit (bs : List ℕ) (x : ℕ) :
    (orAll bs).testBit x = true ↔ ∃ b ∈ bs, b.testBit x = true := by
  have h := Bridge.testBit_foldl_or (fun b : ℕ => b) x bs 0
  unfold orAll
  rw [Nat.zero_testBit] at h
  constructor
  · intro h1
    rcases h.1 h1 with h2 | h2
    · exact absurd h2 Bool.false_ne_true
    · exact h2
  · intro h1
    exact h.2 (Or.inr h1)

theorem getD_mem_of_lt {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem xorsel_sub (bs : List ℕ) (c x : ℕ) (h : (xorsel bs c).testBit x = true) :
    (orAll bs).testBit x = true := by
  rw [orAll_testBit]
  by_contra hcon
  have h1 := xorsel_bit bs c x
  rw [h, bz_true] at h1
  have h2 : ∑ j ∈ Finset.range bs.length, bz (c.testBit j) * bz ((bs.getD j 0).testBit x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h3 : (bs.getD j 0).testBit x = false := by
      cases h4 : (bs.getD j 0).testBit x with
      | false => rfl
      | true => exact absurd ⟨_, getD_mem_of_lt (Finset.mem_range.1 hj), h4⟩ hcon
    rw [h3, bz_false, mul_zero]
  rw [h2] at h1
  exact absurd h1 (by decide)

/-! ### Loops -/

theorem loopN_pers {α : Type} (g : ℕ → α → α) (R : α → Prop) (hg : ∀ c a, R a → R (g c a)) :
    ∀ (n lo : ℕ) (st : α), R st → R (loopN g lo n st) := by
  intro n
  induction n with
  | zero => intro lo st h; exact h
  | succ n ih =>
    intro lo st h
    simp only [loopN]
    exact ih _ _ (hg _ _ h)

/-- `loopN` runs `g` on every `c` of its range. -/
theorem loopN_compl {α : Type} (g : ℕ → α → α) (R : α → Prop) (hg : ∀ c a, R a → R (g c a))
    (c0 : ℕ) (h0 : ∀ a, R (g c0 a)) :
    ∀ (n lo : ℕ) (st : α), lo ≤ c0 → c0 < lo + n → R (loopN g lo n st) := by
  intro n
  induction n with
  | zero => intro lo st h1 h2; omega
  | succ n ih =>
    intro lo st h1 h2
    simp only [loopN]
    by_cases hc : c0 = lo
    · rw [← hc]
      exact loopN_pers g R hg n _ _ (h0 st)
    · exact ih (lo + 1) _ (by omega) (by omega)

theorem foldl_pers {α β : Type} (g : α → β → α) (R : α → Prop) (hg : ∀ a b, R a → R (g a b)) :
    ∀ (l : List β) (st : α), R st → R (l.foldl g st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons b l ih =>
    intro st h
    exact ih _ (hg _ _ h)

/-- A fold reaches every element of its list. -/
theorem foldl_compl {α β : Type} (g : α → β → α) (R : α → Prop) (hg : ∀ a b, R a → R (g a b))
    (b0 : β) (h0 : ∀ a, R (g a b0)) : ∀ (l : List β) (st : α), b0 ∈ l → R (l.foldl g st) := by
  intro l
  induction l with
  | nil => intro st h; exact absurd h List.not_mem_nil
  | cons b l ih =>
    intro st h
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with h1 | h1
    · rw [← h1]
      exact foldl_pers g R hg l _ (h0 st)
    · exact ih _ h1

/-! ### Syndrome bits as counts -/

theorem S_eq_card (t : SliceTab) (w e b : ℕ) :
    S t w e b = (((Finset.range t.nQ).filter fun l =>
      w.testBit l = true ∧ (t.c l e).testBit b = true).card : ZMod 2) := by
  unfold S
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro l _
  exact bz_mul_bz _ _

/-! ### Peeling and erasing -/

/-- What `chkRm` gives for one row. -/
def RmOK (t : SliceTab) (rm : RowMasks) (v : ℕ) : Prop :=
  ∀ e, e < t.E → ∀ b, b < (t.rowsAt e).size →
    rmAt rm v e b >>> t.nQ = 0 ∧ ∀ l, l < t.nQ → (rmAt rm v e b).testBit l = (t.c l e).testBit b

/-- A word inside `D` (bit by bit). -/
def Inside (w D : ℕ) : Prop := ∀ l, w.testBit l = true → D.testBit l = true

theorem peel_row {t : SliceTab} {rm : RowMasks} {v : ℕ} (hrm : RmOK t rm v) {e b : ℕ}
    (he : e < t.E) (hb : b < (t.rowsAt e).size) {w D : ℕ} (hwD : Inside w D)
    (hS : S t w e b = 0) :
    Inside w (let y := rmAt rm v e b &&& D; if y == 1 <<< y.log2 then D ^^^ y else D) := by
  obtain ⟨hhi, hbit⟩ := hrm e he b hb
  simp only
  split
  · rename_i hy
    have hy' : rmAt rm v e b &&& D = 1 <<< (rmAt rm v e b &&& D).log2 := beq_iff_eq.1 hy
    generalize hp : (rmAt rm v e b &&& D).log2 = p at hy'
    have hyp : (rmAt rm v e b &&& D).testBit p = true := by
      rw [hy']
      exact (Bridge.testBit_one_shiftLeft p p).2 rfl
    rw [Nat.testBit_and, Bool.and_eq_true] at hyp
    have hpn : p < t.nQ := by
      by_contra hcon
      rw [Bridge.testBit_of_shiftRight_zero hhi (Nat.le_of_not_lt hcon)] at hyp
      exact Bool.noConfusion hyp.1
    -- the word has no qubit at `p`
    have hwp : w.testBit p = false := by
      have h1 := S_eq_card t w e b
      rw [hS] at h1
      have h2 : ((Finset.range t.nQ).filter fun l =>
          w.testBit l = true ∧ (t.c l e).testBit b = true) ⊆ {p} := by
        intro l hl
        rw [Finset.mem_filter, Finset.mem_range] at hl
        rw [Finset.mem_singleton]
        have h3 : (rmAt rm v e b &&& D).testBit l = true := by
          rw [Nat.testBit_and, hbit l hl.1, hl.2.2, hwD l hl.2.1]
          rfl
        rw [hy'] at h3
        exact ((Bridge.testBit_one_shiftLeft p l).1 h3).symm
      by_contra hcon
      have hw1 : w.testBit p = true := by
        cases h : w.testBit p
        · exact absurd h hcon
        · rfl
      have h4 : ((Finset.range t.nQ).filter fun l =>
          w.testBit l = true ∧ (t.c l e).testBit b = true) = {p} := by
        apply Finset.Subset.antisymm h2
        intro l hl
        rw [Finset.mem_singleton] at hl
        rw [hl, Finset.mem_filter, Finset.mem_range]
        exact ⟨hpn, hw1, by rw [← hbit p hpn]; exact hyp.1⟩
      rw [h4, Finset.card_singleton] at h1
      exact absurd h1.symm (by decide)
    intro l hl
    rw [Nat.testBit_xor, hy', hwD l hl]
    have hlp : p ≠ l := by
      intro h
      rw [← h, hwp] at hl
      exact Bool.noConfusion hl
    have h5 : (1 <<< p).testBit l = false := by
      cases h6 : (1 <<< p).testBit l with
      | false => rfl
      | true => exact absurd ((Bridge.testBit_one_shiftLeft p l).1 h6) hlp
    rw [h5]
    rfl
  · exact hwD

theorem foldl_range_inv {β : Type} (g : β → ℕ → β) (R : β → Prop) :
    ∀ (n : ℕ) (a : β), R a → (∀ a i, i < n → R a → R (g a i)) → R ((List.range n).foldl g a) := by
  intro n
  induction n with
  | zero => intro a h _; exact h
  | succ n ih =>
    intro a h hg
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hg _ n (Nat.lt_succ_self n) (ih a h fun a i hi hR => hg a i (by omega) hR)

theorem peelPass_sound {t : SliceTab} {rm : RowMasks} {v : ℕ} (hrm : RmOK t rm v) {w : ℕ}
    (hker : ∀ e, e < t.E → ∀ b, S t w e b = 0) {D : ℕ} (hwD : Inside w D) :
    Inside w (peelPass t rm v D) := by
  unfold peelPass
  apply foldl_range_inv _ (Inside w) t.E D hwD
  intro D' e he hD'
  apply foldl_range_inv _ (Inside w) _ D' hD'
  intro D'' b hb hD''
  exact peel_row hrm he hb hD'' (hker e he b)

theorem peel_sound {t : SliceTab} {rm : RowMasks} {v : ℕ} (hrm : RmOK t rm v) {w : ℕ}
    (hker : ∀ e, e < t.E → ∀ b, S t w e b = 0) : ∀ (f D : ℕ), Inside w D →
    Inside w (peel t rm v f D) := by
  intro f
  induction f with
  | zero => intro D h; exact h
  | succ f ih =>
    intro D h
    simp only [peel]
    split
    · exact h
    · exact ih _ (peelPass_sound hrm hker h)

/-- Erasing the rows of a selector that meets no column of the word keeps the word. -/
theorem domSel_sound {t : SliceTab} {rm : RowMasks} {v : ℕ} (hrm : RmOK t rm v) {e : ℕ}
    (he : e < t.E) {s w D : ℕ} (hwlt : w >>> t.nQ = 0) (hwD : Inside w D)
    (havoid : ∀ l, w.testBit l = true → ∀ b, s.testBit b = true → (t.c l e).testBit b = false) :
    Inside w (domSel rm v e (t.rowsAt e).size s D) := by
  unfold domSel
  apply foldl_range_inv _ (Inside w) _ D hwD
  intro D' b hb hD'
  split
  · rename_i hs
    intro l hl
    have hln : l < t.nQ := by
      by_contra hcon
      rw [Bridge.testBit_of_shiftRight_zero hwlt (Nat.le_of_not_lt hcon)] at hl
      exact Bool.noConfusion hl
    rw [clr_testBit, hD' l hl, (hrm e he b hb).2 l hln, havoid l hl b hs]
    rfl
  · exact hD'

/-! ### Bits of masks and lists -/

theorem lt_of_shiftRight_zero {x n : ℕ} (h : x >>> n = 0) : x < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bridge.testBit_of_shiftRight_zero h hi

theorem lt_of_inside {w D n : ℕ} (hD : D >>> n = 0) (hw : Inside w D) {l : ℕ}
    (hl : w.testBit l = true) : l < n := by
  by_contra hcon
  have h1 := hw l hl
  rw [Bridge.testBit_of_shiftRight_zero hD (Nat.le_of_not_lt hcon)] at h1
  exact Bool.noConfusion h1

theorem shiftRight_zero_of_inside {w D n : ℕ} (hD : D >>> n = 0) (hw : Inside w D) :
    w >>> n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  cases h : w.testBit (n + i) with
  | false => rfl
  | true =>
    have := lt_of_inside hD hw h
    omega

theorem maskOf_bitsDesc {f w : ℕ} (hw : w < 2 ^ f) : maskOf (bitsDesc f w) = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.2
  rw [Bridge.testBit_maskOf, (bitsDesc_spec f w hw).1]

/-- Zero `sigS` in a cell: every syndrome bit of the cell is zero. -/
theorem S_of_sigS {t : SliceTab} {w e : ℕ} (hw : w >>> t.nQ = 0) (h : sigS t w e = 0) (b : ℕ) :
    S t w e b = 0 := by
  have hlt : w < 2 ^ (t.nQ + 1) :=
    lt_of_lt_of_le (lt_of_shiftRight_zero hw) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨hmem, hnd⟩ := bitsDesc_spec (t.nQ + 1) w hlt
  have hT : ∀ l ∈ bitsDesc (t.nQ + 1) w, l < t.nQ := by
    intro l hl
    by_contra hcon
    rw [hmem, Bridge.testBit_of_shiftRight_zero hw (Nat.le_of_not_lt hcon)] at hl
    exact Bool.noConfusion hl
  have h1 := sigCell_bit t (bitsDesc (t.nQ + 1) w) hnd hT e b
  rw [maskOf_bitsDesc hlt] at h1
  have h2 : sigCell t (bitsDesc (t.nQ + 1) w) e = 0 := h
  rw [h2, Nat.zero_testBit, bz_false] at h1
  exact h1.symm

theorem foldl_xor_list (g : ℕ → ℕ) (x : ℕ) : ∀ (L : List ℕ) (a : ℕ),
    bz ((L.foldl (fun a b => a ^^^ g b) a).testBit x) =
      bz (a.testBit x) + (L.map fun b => bz ((g b).testBit x)).sum := by
  intro L
  induction L with
  | nil => intro a; simp
  | cons b L ih =>
    intro a
    rw [List.foldl_cons, ih, Nat.testBit_xor, bz_xor, List.map_cons, List.sum_cons, add_assoc]

/-- The sum over the bits of `z` (all below `r`) as a sum over `range r`. -/
theorem sum_bitsDesc (z r : ℕ) (hz : z >>> r = 0) (F : ℕ → ZMod 2) :
    ((bitsDesc (r + 1) z).map F).sum = ∑ b ∈ Finset.range r, bz (z.testBit b) * F b := by
  have hlt : z < 2 ^ (r + 1) :=
    lt_of_lt_of_le (lt_of_shiftRight_zero hz) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨hmem, hnd⟩ := bitsDesc_spec (r + 1) z hlt
  rw [← List.sum_toFinset _ hnd]
  have h1 : (bitsDesc (r + 1) z).toFinset = (Finset.range r).filter fun b => z.testBit b = true := by
    ext b
    rw [List.mem_toFinset, hmem, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hcon
      rw [Bridge.testBit_of_shiftRight_zero hz (Nat.le_of_not_lt hcon)] at h
      exact Bool.noConfusion h
    · exact fun h => h.2
  rw [h1, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  cases z.testBit b <;> simp [bz_eq_ite]

theorem foldl_range_xor (F : ℕ → ℕ → ℕ) (x : ℕ) (G : ℕ → ZMod 2) :
    ∀ (n a : ℕ), (∀ e a, e < n → bz ((F e a).testBit x) = bz (a.testBit x) + G e) →
      bz (((List.range n).foldl (fun a e => F e a) a).testBit x) =
        bz (a.testBit x) + ∑ e ∈ Finset.range n, G e := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a hF
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← add_assoc,
      ← ih a (fun e a he => hF e a (by omega))]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hF n _ (Nat.lt_succ_self n)

/-- `solveS` is the sum of the dual sets over the bits of the column. -/
theorem solveS_bit (t : SliceTab) (k : KCert) (l x : ℕ)
    (hcol : ∀ e, e < t.E → t.c l e >>> (t.rowsAt e).size = 0) :
    bz ((solveS t k l).testBit x) =
      ∑ e ∈ Finset.range t.E, ∑ b ∈ Finset.range (t.rowsAt e).size,
        bz ((t.c l e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x) := by
  unfold solveS
  rw [foldl_range_xor (fun e a => (bitsDesc ((t.rowsAt e).size + 1) (t.c l e)).foldl
      (fun a b => a ^^^ (k.dualT.getD e #[]).getD b 0) a) x
      (fun e => ∑ b ∈ Finset.range (t.rowsAt e).size,
        bz ((t.c l e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x)) t.E 0
      (fun e a he => by
        rw [foldl_xor_list, sum_bitsDesc _ _ (hcol e he)]),
    Nat.zero_testBit, bz_false, zero_add]

/-! ### What `chkCertD` gives -/

structure KOKD (t : SliceTab) (D : ℕ) (k : KCert) : Prop where
  len : k.basis.length = k.free.length
  Dhi : D >>> t.nQ = 0
  freeD : maskOf k.free &&& D = maskOf k.free
  nf : k.nf = D ^^^ maskOf k.free
  freelt : ∀ i, i < k.basis.length → k.free.getD i 0 < t.nQ
  bD : ∀ i, i < k.basis.length → k.basis.getD i 0 &&& D = k.basis.getD i 0
  bfree : ∀ i j, i < k.basis.length → j < k.basis.length →
    ((k.basis.getD i 0).testBit (k.free.getD j 0) = true ↔ i = j)
  bker : ∀ i, i < k.basis.length → ∀ e, e < t.E → sigS t (k.basis.getD i 0) e = 0
  dual : ∀ l, k.nf.testBit l = true → solveS t k l &&& k.nf = 1 <<< l

theorem KOKD.of_chk {t : SliceTab} {D : ℕ} {k : KCert} (h : chkCertD t D k = true) : KOKD t D k := by
  unfold chkCertD at h
  obtain ⟨h5, hF⟩ := Bridge.and_true' h
  obtain ⟨h4, hE⟩ := Bridge.and_true' h5
  obtain ⟨h3, hD⟩ := Bridge.and_true' h4
  obtain ⟨h2, hC⟩ := Bridge.and_true' h3
  obtain ⟨hA, hB⟩ := Bridge.and_true' h2
  have hE' := fun i hi => Bridge.allR_iff.1 hE i hi
  have hDhi : D >>> t.nQ = 0 := beq_iff_eq.1 hB
  have hnf : k.nf = D ^^^ maskOf k.free := beq_iff_eq.1 hD
  refine ⟨beq_iff_eq.1 hA, hDhi, beq_iff_eq.1 hC, hnf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h6, -⟩ := Bridge.and_true' (hE' i hi)
    obtain ⟨h7, -⟩ := Bridge.and_true' h6
    obtain ⟨h8, -⟩ := Bridge.and_true' h7
    exact of_decide_eq_true h8
  · intro i hi
    obtain ⟨h6, -⟩ := Bridge.and_true' (hE' i hi)
    obtain ⟨h7, -⟩ := Bridge.and_true' h6
    obtain ⟨-, h8⟩ := Bridge.and_true' h7
    exact beq_iff_eq.1 h8
  · intro i j hi hj
    obtain ⟨h6, -⟩ := Bridge.and_true' (hE' i hi)
    obtain ⟨-, h7⟩ := Bridge.and_true' h6
    have h8 : (k.basis.getD i 0).testBit (k.free.getD j 0) = (i == j) :=
      beq_iff_eq.1 (Bridge.allR_iff.1 h7 j hj)
    rw [h8]
    exact beq_iff_eq
  · intro i hi e he
    obtain ⟨-, h6⟩ := Bridge.and_true' (hE' i hi)
    exact beq_iff_eq.1 (Bridge.allR_iff.1 h6 e he)
  · intro l hl
    have hlt : k.nf < 2 ^ (t.nQ + 1) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      have hfD : maskOf k.free &&& D = maskOf k.free := beq_iff_eq.1 hC
      rw [hnf, Nat.testBit_xor, Bridge.testBit_of_shiftRight_zero hDhi (by omega)]
      have h1 : (maskOf k.free).testBit i = false := by
        rw [← hfD, Nat.testBit_and, Bridge.testBit_of_shiftRight_zero hDhi (by omega),
          Bool.and_false]
      rw [h1]
      rfl
    have hmem : l ∈ bitsDesc (t.nQ + 1) k.nf := ((bitsDesc_spec _ _ hlt).1 l).2 hl
    exact beq_iff_eq.1 (List.all_eq_true.1 hF l hmem)

theorem inside_of_and {b D : ℕ} (h : b &&& D = b) : Inside b D := by
  intro l hl
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hl
  exact hl.2

theorem xorSelL_sub (bs : List ℕ) (sel : ℕ → Bool) (x : ℕ)
    (h : (xorSelL bs sel 0 0).testBit x = true) : (orAll bs).testBit x = true := by
  rw [orAll_testBit]
  by_contra hcon
  have h1 := xorSelL_bit sel x bs 0 0
  rw [h, bz_true, Nat.zero_testBit, bz_false, zero_add] at h1
  have h2 : ∑ j ∈ Finset.range bs.length, bz (sel (0 + j)) * bz ((bs.getD j 0).testBit x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h3 : (bs.getD j 0).testBit x = false := by
      cases h4 : (bs.getD j 0).testBit x with
      | false => rfl
      | true => exact absurd ⟨_, getD_mem_of_lt (Finset.mem_range.1 hj), h4⟩ hcon
    rw [h3, bz_false, mul_zero]
  rw [h2] at h1
  exact absurd h1 (by decide)

/-- **The shortened kernel.**  A kernel word inside the domain of a certificate that passes
`chkCertD` is the sum of the basis vectors at whose free positions it has a qubit. -/
theorem kcertD_decomp {t : SliceTab} {D : ℕ} {k : KCert} (hk : KOKD t D k)
    (hcols : ∀ l, l < t.nQ → ∀ e, e < t.E → t.c l e >>> (t.rowsAt e).size = 0)
    {w : ℕ} (hwD : Inside w D) (hker : ∀ e, e < t.E → ∀ b, S t w e b = 0) :
    w = xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 0 := by
  have hzbit : ∀ x, bz ((xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit x) =
      bz (w.testBit x) + ∑ j ∈ Finset.range k.basis.length,
        bz (w.testBit (k.free.getD j 0)) * bz ((k.basis.getD j 0).testBit x) := by
    intro x
    rw [xorSelL_bit]
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.zero_add]
  have hbD : ∀ j, j < k.basis.length → Inside (k.basis.getD j 0) D :=
    fun j hj => inside_of_and (hk.bD j hj)
  -- (1) inside `D`
  have hzD : Inside (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w) D := by
    intro x hx
    by_contra hDx
    have hw0 : w.testBit x = false := by
      cases h : w.testBit x with
      | false => rfl
      | true => exact absurd (hwD x h) hDx
    have hsum : ∑ j ∈ Finset.range k.basis.length,
        bz (w.testBit (k.free.getD j 0)) * bz ((k.basis.getD j 0).testBit x) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have h3 : (k.basis.getD j 0).testBit x = false := by
        cases h4 : (k.basis.getD j 0).testBit x with
        | false => rfl
        | true => exact absurd (hbD j (Finset.mem_range.1 hj) x h4) hDx
      rw [h3, bz_false, mul_zero]
    have h1 := hzbit x
    rw [hx, bz_true, hw0, bz_false, zero_add, hsum] at h1
    exact absurd h1 (by decide)
  -- (2) no free position
  have hzfree : ∀ j0, j0 < k.basis.length →
      (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit (k.free.getD j0 0)
        = false := by
    intro j0 hj0
    apply bz_inj
    rw [hzbit, bz_false, Finset.sum_eq_single j0]
    · rw [(hk.bfree j0 j0 hj0 hj0).2 rfl, bz_true, mul_one]
      exact zmod2_add_self _
    · intro j hj hne
      have h1 : (k.basis.getD j 0).testBit (k.free.getD j0 0) = false := by
        cases h2 : (k.basis.getD j 0).testBit (k.free.getD j0 0) with
        | false => rfl
        | true => exact absurd ((hk.bfree j j0 (Finset.mem_range.1 hj) hj0).1 h2) hne
      rw [h1, bz_false, mul_zero]
    · intro hj
      exact absurd (Finset.mem_range.2 hj0) hj
  -- (3) zero syndrome
  have hzS : ∀ e, e < t.E → ∀ b,
      S t (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w) e b = 0 := by
    intro e he b
    rw [S_xorSelL t e b _ k.basis 0 w (fun j hj =>
      S_of_sigS (shiftRight_zero_of_inside hk.Dhi (hbD j hj)) (hk.bker j hj e he) b)]
    exact hker e he b
  -- the positions of `nf`
  have hnfbit : ∀ x, k.nf.testBit x = true ↔ D.testBit x = true ∧ x ∉ k.free := by
    intro x
    rw [hk.nf, Nat.testBit_xor]
    have hfD := inside_of_and hk.freeD
    constructor
    · intro h
      cases hD : D.testBit x with
      | false =>
        rw [hD] at h
        have h1 : (maskOf k.free).testBit x = true := by simpa using h
        exact absurd (hfD x h1) (by rw [hD]; exact Bool.false_ne_true)
      | true =>
        refine ⟨rfl, fun hm => ?_⟩
        rw [hD, (Bridge.testBit_maskOf k.free x).2 hm] at h
        exact Bool.noConfusion h
    · rintro ⟨h1, h2⟩
      have h3 : (maskOf k.free).testBit x = false := by
        cases h4 : (maskOf k.free).testBit x with
        | false => rfl
        | true => exact absurd ((Bridge.testBit_maskOf k.free x).1 h4) h2
      rw [h1, h3]
      rfl
  -- (4) no position of `nf`
  have hznf : ∀ x, k.nf.testBit x = true →
      (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit x = false := by
    intro x hx
    have hxn : x < t.nQ := by
      by_contra hcon
      have h1 := ((hnfbit x).1 hx).1
      rw [Bridge.testBit_of_shiftRight_zero hk.Dhi (Nat.le_of_not_lt hcon)] at h1
      exact Bool.noConfusion h1
    have key : ∀ l, l < t.nQ →
        bz ((xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit l) *
          bz ((solveS t k l).testBit x) =
        if l = x then bz ((xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit x)
        else 0 := by
      intro l hl
      cases hzl : (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit l with
      | false =>
        rw [bz_false, zero_mul]
        by_cases hlx : l = x
        · rw [ite_eq_left hlx, ← hlx, hzl, bz_false]
        · rw [ite_eq_right hlx]
      | true =>
        have hnfl : k.nf.testBit l = true := by
          refine (hnfbit l).2 ⟨hzD l hzl, fun hm => ?_⟩
          obtain ⟨j0, hj0, hj0'⟩ := getD_of_mem hm
          rw [← hk.len] at hj0
          rw [← hj0', hzfree j0 hj0] at hzl
          exact Bool.noConfusion hzl
        have h5 : (solveS t k l).testBit x = decide (l = x) := by
          have h6 := congrArg (fun y => y.testBit x) (hk.dual l hnfl)
          simp only [Nat.testBit_and, hx, Bool.and_true] at h6
          rw [h6, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rw [h5, bz_true, one_mul]
        by_cases hlx : l = x
        · rw [ite_eq_left hlx, decide_eq_true hlx, ← hlx, hzl]
        · rw [ite_eq_right hlx, decide_eq_false hlx, bz_false]
    apply bz_inj
    rw [bz_false]
    have h1 : bz ((xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit x) =
        ∑ l ∈ Finset.range t.nQ,
          bz ((xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit l) *
            bz ((solveS t k l).testBit x) := by
      rw [Finset.sum_congr rfl (fun l hl => key l (Finset.mem_range.1 hl)),
        Finset.sum_ite_eq' (Finset.range t.nQ) x, ite_eq_left (Finset.mem_range.2 hxn)]
    rw [h1, Finset.sum_congr rfl (fun l hl => by
      rw [solveS_bit t k l x (hcols l (Finset.mem_range.1 hl))])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e he
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    have h2 : ∑ l ∈ Finset.range t.nQ,
        bz ((xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit l) *
          (bz ((t.c l e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x)) =
        S t (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w) e b *
          bz (((k.dualT.getD e #[]).getD b 0).testBit x) := by
      unfold S
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [h2, hzS e (Finset.mem_range.1 he) b, zero_mul]
  -- (5) the reduced word is zero
  have hz0 : xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w = 0 := by
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.zero_testBit]
    cases hzx : (xorSelL k.basis (fun i => w.testBit (k.free.getD i 0)) 0 w).testBit x with
    | false => rfl
    | true =>
      exfalso
      have hDx := hzD x hzx
      by_cases hfx : x ∈ k.free
      · obtain ⟨j0, hj0, hj0'⟩ := getD_of_mem hfx
        rw [← hk.len] at hj0
        rw [← hj0', hzfree j0 hj0] at hzx
        exact Bool.noConfusion hzx
      · rw [hznf x ((hnfbit x).2 ⟨hDx, hfx⟩)] at hzx
        exact Bool.noConfusion hzx
  -- (6) add the basis vectors back
  rw [xorSelL_acc] at hz0
  apply Nat.eq_of_testBit_eq
  intro i
  apply bz_inj
  have h7 := congrArg (fun y => bz (y.testBit i)) hz0
  simp only [Nat.testBit_xor, bz_xor, Nat.zero_testBit, bz_false] at h7
  exact Bridge.z2_eq_of_add h7

/-- The word lies in the support of the basis. -/
theorem inside_orAll_basis {t : SliceTab} {D : ℕ} {k : KCert} (hk : KOKD t D k)
    (hcols : ∀ l, l < t.nQ → ∀ e, e < t.E → t.c l e >>> (t.rowsAt e).size = 0)
    {w : ℕ} (hwD : Inside w D) (hker : ∀ e, e < t.E → ∀ b, S t w e b = 0) :
    Inside w (orAll k.basis) := by
  intro x hx
  rw [kcertD_decomp hk hcols hwD hker] at hx
  exact xorSelL_sub _ _ x hx

/-- The number of basis vectors in the sum is at most the weight of the word. -/
theorem selCount_le {t : SliceTab} {D : ℕ} {k : KCert} (hk : KOKD t D k) (w : ℕ) :
    selCount (fun i => w.testBit (k.free.getD i 0)) k.basis.length 0 ≤ (bitSet w).card := by
  have h1 := selCount_free (fun q => w.testBit q) k.free []
  simp only [List.nil_append, List.length_nil] at h1
  rw [hk.len, h1]
  have hnd : k.free.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.val < k.basis.length := by rw [hk.len]; exact i.isLt
    have hj : j.val < k.basis.length := by rw [hk.len]; exact j.isLt
    have e1 : k.free.getD i.val 0 = k.free.get i := by
      rw [List.getD_eq_getElem _ _ i.isLt]; rfl
    have e2 : k.free.getD j.val 0 = k.free.get j := by
      rw [List.getD_eq_getElem _ _ j.isLt]; rfl
    have h2 := (hk.bfree i.val i.val hi hi).2 rfl
    rw [e1, hij, ← e2] at h2
    exact Fin.ext ((hk.bfree i.val j.val hi hj).1 h2)
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  apply Finset.card_le_card
  intro q hq
  rw [List.mem_toFinset, List.mem_filter] at hq
  exact mem_bitSet.2 hq.2

/-! ### The cover step -/

theorem planOK_parts {t : SliceTab} {W : ℕ} {p : Plan} (h : planOK t W p = true) :
    p.e < t.E ∧ t.cwAt p.e ≤ 2 ∧ disjointFrom 0 p.groups = true ∧
      coverNeed (t.cwAt p.e) W + 1 ≤ (p.groups.map List.length).sum := by
  unfold planOK at h
  obtain ⟨h3, h4⟩ := Bridge.and_true' h
  obtain ⟨h2, hD⟩ := Bridge.and_true' h3
  obtain ⟨h1, hC⟩ := Bridge.and_true' h2
  exact ⟨of_decide_eq_true h1, of_decide_eq_true hC, hD, of_decide_eq_true h4⟩

theorem bitSet_or (a b : ℕ) : bitSet (a ||| b) = bitSet a ∪ bitSet b := by
  ext i
  rw [Finset.mem_union, mem_bitSet, mem_bitSet, mem_bitSet, Nat.testBit_or, Bool.or_eq_true]

theorem bitSet_disjoint {a b : ℕ} (h : a &&& b = 0) : Disjoint (bitSet a) (bitSet b) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  have h1 := congrArg (fun y => y.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at h1
  rw [mem_bitSet.1 ha, mem_bitSet.1 hb] at h1
  exact Bool.noConfusion h1

/-- Groups with pairwise disjoint supports: the rows of `O` in the groups add up to at most
`|O|`. -/
theorem disjointFrom_sum (O : Finset ℕ) : ∀ (gs : List (List ℕ)) (acc : ℕ),
    disjointFrom acc gs = true →
      (gs.map fun g => (O ∩ bitSet (orAll g)).card).sum + (O ∩ bitSet acc).card ≤ O.card := by
  intro gs
  induction gs with
  | nil =>
    intro acc _
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    exact Finset.card_le_card Finset.inter_subset_left
  | cons g gs ih =>
    intro acc h
    simp only [disjointFrom] at h
    obtain ⟨h1, h2⟩ := Bridge.and_true' h
    have h3 := ih _ h2
    have hdis := bitSet_disjoint (beq_iff_eq.1 h1)
    have h4 : (O ∩ bitSet (acc ||| orAll g)).card =
        (O ∩ bitSet acc).card + (O ∩ bitSet (orAll g)).card := by
      rw [bitSet_or, Finset.inter_union_distrib_left]
      apply Finset.card_union_of_disjoint
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdis)
    rw [List.map_cons, List.sum_cons]
    omega

theorem sum_map_le {β : Type} (f g : β → ℕ) : ∀ l : List β, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro h
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- **Cover step.**  For a kernel word of weight `≤ W` some group of a valid plan has a nonzero
combination of its masks that contains no row met by the word. -/
theorem cover_step {t : SliceTab} {W : ℕ} {p : Plan} (hp : planOK t W p = true)
    (hcolw : ∀ l, l < t.nQ → (bitSet (t.c l p.e)).card ≤ t.cwAt p.e)
    {w : ℕ} (hw : w >>> t.nQ = 0) (hwW : (bitSet w).card ≤ W)
    (hker : ∀ b, S t w p.e b = 0) :
    ∃ g ∈ p.groups, ∃ cc, 1 ≤ cc ∧ cc < 2 ^ g.length ∧
      ∀ l, w.testBit l = true → ∀ b, (xorsel g cc).testBit b = true →
        (t.c l p.e).testBit b = false := by
  obtain ⟨-, hcw, hdis, hsum⟩ := planOK_parts hp
  -- the rows met by the word
  set x := bitSet w with hx
  have hxlt : ∀ l ∈ x, l < t.nQ := by
    intro l hl
    by_contra hcon
    rw [hx, mem_bitSet, Bridge.testBit_of_shiftRight_zero hw (Nat.le_of_not_lt hcon)] at hl
    exact Bool.noConfusion hl
  set O := x.biUnion fun l => bitSet (t.c l p.e) with hO
  -- every met row is met an even number of times, hence at least twice
  have hcnt : ∀ b ∈ O, 2 ≤ (x.filter fun l => b ∈ bitSet (t.c l p.e)).card := by
    intro b hb
    have h1 := S_eq_card t w p.e b
    rw [hker b] at h1
    have h2 : ((Finset.range t.nQ).filter fun l =>
        w.testBit l = true ∧ (t.c l p.e).testBit b = true) =
        x.filter fun l => b ∈ bitSet (t.c l p.e) := by
      ext l
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, hx, mem_bitSet, mem_bitSet]
      constructor
      · intro h
        exact ⟨h.2.1, h.2.2⟩
      · intro h
        exact ⟨hxlt l (mem_bitSet.2 h.1), h.1, h.2⟩
    rw [h2] at h1
    have heven := (ZMod.natCast_eq_zero_iff_even).1 h1.symm
    obtain ⟨l, hl, hbl⟩ := Finset.mem_biUnion.1 hb
    have hpos : 0 < (x.filter fun l => b ∈ bitSet (t.c l p.e)).card :=
      Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨hl, hbl⟩⟩
    obtain ⟨r, hr⟩ := heven
    omega
  -- double counting
  have hdc : ∑ b ∈ O, (x.filter fun l => b ∈ bitSet (t.c l p.e)).card =
      ∑ l ∈ x, (bitSet (t.c l p.e)).card := by
    have h1 : ∀ b ∈ O, (x.filter fun l => b ∈ bitSet (t.c l p.e)).card =
        ∑ l ∈ x, if b ∈ bitSet (t.c l p.e) then 1 else 0 := by
      intro b _
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← Finset.card_filter]
    congr 1
    ext b
    rw [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨Finset.mem_biUnion.2 ⟨l, hl, h⟩, h⟩
  have hOx : O.card ≤ coverNeed (t.cwAt p.e) W := by
    have h1 : ∑ b ∈ O, 2 ≤ ∑ b ∈ O, (x.filter fun l => b ∈ bitSet (t.c l p.e)).card :=
      Finset.sum_le_sum hcnt
    have h2 : ∑ l ∈ x, (bitSet (t.c l p.e)).card ≤ ∑ l ∈ x, t.cwAt p.e :=
      Finset.sum_le_sum fun l hl => hcolw l (hxlt l hl)
    rw [hdc] at h1
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    have hx' : x.card ≤ W := hwW
    unfold coverNeed
    split
    · rename_i h1'
      have : x.card * t.cwAt p.e ≤ x.card * 1 := Nat.mul_le_mul_left _ h1'
      omega
    · have : x.card * t.cwAt p.e ≤ x.card * 2 := Nat.mul_le_mul_left _ hcw
      omega
  -- some group meets fewer rows of `O` than it has masks
  obtain ⟨g, hg, hfew⟩ : ∃ g ∈ p.groups, (O ∩ bitSet (orAll g)).card < g.length := by
    by_contra hcon
    have hall : ∀ g ∈ p.groups, g.length ≤ (O ∩ bitSet (orAll g)).card := by
      intro g hg
      by_contra h
      exact hcon ⟨g, hg, Nat.lt_of_not_le h⟩
    have h1 := sum_map_le List.length (fun g => (O ∩ bitSet (orAll g)).card) p.groups hall
    have h2 := disjointFrom_sum O p.groups 0 hdis
    omega
  -- two combinations agree on the met rows of the group
  set O' := O ∩ bitSet (orAll g) with hO'
  have hc : O'.powerset.card < (Finset.range (2 ^ g.length)).card := by
    rw [Finset.card_powerset, Finset.card_range]
    exact Nat.pow_lt_pow_right (by norm_num) hfew
  obtain ⟨c1, hc1, c2, hc2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun cc => O'.filter fun b => (xorsel g cc).testBit b = true)
    (fun cc _ => Finset.mem_powerset.2 (Finset.filter_subset _ _))
  refine ⟨g, hg, c1 ^^^ c2, ?_, ?_, ?_⟩
  · by_contra h0
    have h1 : c1 ^^^ c2 = 0 := by omega
    apply hne
    calc c1 = c1 ^^^ (c2 ^^^ c2) := by rw [Nat.xor_self, Nat.xor_zero]
      _ = (c1 ^^^ c2) ^^^ c2 := by rw [Nat.xor_assoc]
      _ = c2 := by rw [h1, Nat.zero_xor]
  · exact Nat.xor_lt_two_pow (Finset.mem_range.1 hc1) (Finset.mem_range.1 hc2)
  · intro l hl b hb
    cases hlb : (t.c l p.e).testBit b with
    | false => rfl
    | true =>
      exfalso
      have hbO : b ∈ O := Finset.mem_biUnion.2 ⟨l, mem_bitSet.2 hl, mem_bitSet.2 hlb⟩
      have hbG : b ∈ bitSet (orAll g) := mem_bitSet.2 (xorsel_sub g _ b hb)
      have hbO' : b ∈ O' := Finset.mem_inter.2 ⟨hbO, hbG⟩
      rw [xorsel_xor, Nat.testBit_xor] at hb
      have h1 := congrArg (fun F => b ∈ F) heq
      simp only [Finset.mem_filter, eq_iff_iff] at h1
      have h2 := h1
      cases h3 : (xorsel g c1).testBit b <;> cases h4 : (xorsel g c2).testBit b <;>
        simp_all

/-! ### Information sets -/

theorem free_nodup {t : SliceTab} {D : ℕ} {k : KCert} (hk : KOKD t D k) : k.free.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hi : i.val < k.basis.length := by rw [hk.len]; exact i.isLt
  have hj : j.val < k.basis.length := by rw [hk.len]; exact j.isLt
  have e1 : k.free.getD i.val 0 = k.free.get i := by
    rw [List.getD_eq_getElem _ _ i.isLt]; rfl
  have e2 : k.free.getD j.val 0 = k.free.get j := by
    rw [List.getD_eq_getElem _ _ j.isLt]; rfl
  have h2 := (hk.bfree i.val i.val hi hi).2 rfl
  rw [e1, hij, ← e2] at h2
  exact Fin.ext ((hk.bfree i.val j.val hi hj).1 h2)

theorem selCount_eq_inter {t : SliceTab} {D : ℕ} {k : KCert} (hk : KOKD t D k) (w : ℕ) :
    selCount (fun i => w.testBit (k.free.getD i 0)) k.basis.length 0 =
      (bitSet w ∩ bitSet (maskOf k.free)).card := by
  have h1 := selCount_free (fun q => w.testBit q) k.free []
  simp only [List.nil_append, List.length_nil] at h1
  rw [hk.len, h1, ← List.toFinset_card_of_nodup ((free_nodup hk).filter _)]
  congr 1
  ext q
  rw [List.mem_toFinset, List.mem_filter, Finset.mem_inter, mem_bitSet, mem_bitSet,
    Bridge.testBit_maskOf]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem disjFree_sum (O : Finset ℕ) : ∀ (ks : List KCert) (acc : ℕ),
    disjFree acc ks = true →
      (ks.map fun k => (O ∩ bitSet (maskOf k.free)).card).sum + (O ∩ bitSet acc).card ≤
        O.card := by
  intro ks
  induction ks with
  | nil =>
    intro acc _
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    exact Finset.card_le_card Finset.inter_subset_left
  | cons k ks ih =>
    intro acc h
    simp only [disjFree] at h
    obtain ⟨h1, h2⟩ := Bridge.and_true' h
    have h3 := ih _ h2
    have hdis := bitSet_disjoint (beq_iff_eq.1 h1)
    have h4 : (O ∩ bitSet (acc ||| maskOf k.free)).card =
        (O ∩ bitSet acc).card + (O ∩ bitSet (maskOf k.free)).card := by
      rw [bitSet_or, Finset.inter_union_distrib_left]
      apply Finset.card_union_of_disjoint
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdis)
    rw [List.map_cons, List.sum_cons]
    omega

theorem infoOK_parts {t : SliceTab} {D : ℕ} {ks : List KCert} (h : infoOK t D ks = true) :
    ks ≠ [] ∧ (∀ k ∈ ks, chkCertD t D k = true) ∧ disjFree 0 ks = true := by
  unfold infoOK at h
  obtain ⟨h1, h3⟩ := Bridge.and_true' h
  obtain ⟨h0, h2⟩ := Bridge.and_true' h1
  refine ⟨fun he => ?_, List.all_eq_true.1 h2, h3⟩
  rw [he] at h0
  exact Bool.noConfusion h0

theorem popGt_sound : ∀ (f w acc W : ℕ), popGt f w acc W = true → W < acc + (bitSet w).card := by
  intro f
  induction f with
  | zero => intro w acc W h; simp [popGt] at h
  | succ f ih =>
    intro w acc W h
    simp only [popGt] at h
    split at h
    · exact absurd h Bool.false_ne_true
    · have h2 := pop48_le (w % 281474976710656)
      have h3 := card_bitSet_split w 48
      have e1 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
      rw [e1] at h3
      split at h
      · omega
      · have := ih _ _ _ h
        omega

/-! ### The recursive search -/

/-- What the cover search uses about the tables of slice `v`. -/
structure CovTab (c : Ctx11) (v : ℕ) : Prop where
  rm : RmOK (c.tab v) c.rm v
  colhi : ∀ l, l < (c.tab v).nQ → ∀ e, e < (c.tab v).E →
    (c.tab v).c l e >>> ((c.tab v).rowsAt e).size = 0
  colw : ∀ l, l < (c.tab v).nQ → ∀ e, e < (c.tab v).E →
    (bitSet ((c.tab v).c l e)).card ≤ (c.tab v).cwAt e

theorem pureLeaf_mono' (c : Ctx2) (W v w : ℕ) (st : Stats2) :
    st.bad ≤ (pureLeaf c W v w st).bad := pureLeaf_mono c W v w st

theorem leafW_mono (c : Ctx11) (W v w : ℕ) (st : Stats2) : st.bad ≤ (leafW c W v w st).bad := by
  unfold leafW
  simp only
  split
  · exact Nat.le_refl _
  · exact foldl_pers (fun st u => pureLeaf c.c2 W u w st) (fun a => st.tick.bad ≤ a.bad)
      (fun a u h => le_trans h (pureLeaf_mono c.c2 W u w a)) _ _ (Nat.le_refl _)

theorem kenumB_mono {α : Type} (leaf : ℕ → α → α) (bad : α → ℕ)
    (hleaf : ∀ z a, bad a ≤ bad (leaf z a)) (bs : List ℕ) (m acc : ℕ) (st : α) :
    bad st ≤ bad (kenumB leaf bs m acc st) :=
  kenumB_pers leaf (fun a => bad st ≤ bad a) (fun z a h => le_trans h (hleaf z a)) bs m acc st
    (Nat.le_refl _)

theorem exhaust_mono (c : Ctx11) (W v : ℕ) :
    ∀ fuel D st, st.bad ≤ (exhaust c W v fuel D st).bad := by
  intro fuel
  induction fuel with
  | zero =>
    intro D st
    simp only [exhaust, Stats2.fail]
    omega
  | succ fuel ih =>
    intro D st
    simp only [exhaust]
    have hk : ∀ (bs : List ℕ) (m : ℕ) (a : Stats2), st.bad ≤ a.bad →
        st.bad ≤ (kenumB (leafW c W v) bs m 0 a).bad :=
      fun bs m a h => le_trans h (kenumB_mono _ Stats2.bad (leafW_mono c W v) bs m 0 a)
    split
    · simp only [Stats2.node]; omega
    · split
      · simp only [Stats2.fail]; omega
      · split
        · simp only [Stats2.node]; omega
        · split
          · exact hk _ _ _ (by simp only [cntKer, Stats2.node]; omega)
          · split
            · refine foldl_pers _ (fun a : Stats2 => st.bad ≤ a.bad) ?_ _ _ ?_
              · intro a kj h
                exact hk _ _ _ h
              · simp only [cntInfo, cntKer, Stats2.node]; omega
            · split
              · exact hk _ _ _ (by simp only [cntWalk, cntKer, Stats2.node]; omega)
              · split
                · exact hk _ _ _ (by simp only [cntWalk, cntKer, Stats2.node]; omega)
                · refine foldl_pers _ (fun a : Stats2 => st.bad ≤ a.bad) ?_ _ _ ?_
                  · intro a g h
                    exact loopN_pers _ (fun a : Stats2 => st.bad ≤ a.bad)
                      (fun cc a' h' => le_trans h' (ih _ _)) _ _ _ h
                  · simp only [cntStep, cntKer, Stats2.node]; omega

theorem inside_zero {w : ℕ} (h : Inside w 0) : w = 0 := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [Nat.zero_testBit]
  cases hl : w.testBit l with
  | false => rfl
  | true =>
    have := h l hl
    rw [Nat.zero_testBit] at this
    exact Bool.noConfusion this

theorem inside_and {w a b : ℕ} (ha : Inside w a) (hb : Inside w b) : Inside w (a &&& b) := by
  intro l hl
  rw [Nat.testBit_and, ha l hl, hb l hl]
  rfl

/-- **The cover search reaches every light kernel word inside its domain.** -/
theorem exhaust_compl {c : Ctx11} {W v : ℕ} (ht : CovTab c v) {w : ℕ} (G : Prop)
    (hw0 : w ≠ 0) (hwlt : w >>> (c.tab v).nQ = 0) (hwW : (bitSet w).card ≤ W)
    (hker : ∀ e, e < (c.tab v).E → ∀ b, S (c.tab v) w e b = 0)
    (hleaf : ∀ a, (leafW c W v w a).bad = 0 → G) :
    ∀ fuel D st, Inside w D → (exhaust c W v fuel D st).bad = 0 → G := by
  intro fuel
  induction fuel with
  | zero =>
    intro D st _ hb
    simp only [exhaust, Stats2.fail] at hb
    omega
  | succ fuel ih =>
    intro D st hD hb
    have hD1 := peel_sound ht.rm hker ((c.tab v).nQ + 1) D hD
    simp only [exhaust] at hb
    generalize peel (c.tab v) c.rm v ((c.tab v).nQ + 1) D = D1 at hb hD1
    by_cases hz : D1 = 0
    · rw [hz] at hD1
      exact absurd (inside_zero hD1) hw0
    simp only [hz, ↓reduceIte] at hb
    generalize kernD (c.tab v) (c.vecs.getD v #[]) D1 = k at hb
    cases hck : chkCertD (c.tab v) D1 k with
    | false =>
      simp only [hck, Bool.not_false, ↓reduceIte, Stats2.fail] at hb
      omega
    | true =>
      have hk := KOKD.of_chk hck
      have hdec := kcertD_decomp hk ht.colhi hD1 hker
      simp only [hck, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      -- the walk of all sums of at most `W` basis vectors
      have hwalk : ∀ a, (kenumB (leafW c W v) k.basis W 0 a).bad = 0 → G := by
        intro a ha
        refine kenumB_compl (leafW c W v) (fun a : Stats2 => a.bad = 0 → G)
          (fun z a hw hb' => hw (by have := leafW_mono c W v z a; omega))
          (fun i => w.testBit (k.free.getD i 0)) k.basis W 0 0 a
          (le_trans (selCount_le hk w) hwW) (fun a' => ?_) ha
        rw [← hdec]
        exact hleaf a'
      by_cases hemp : k.basis.isEmpty = true
      · exfalso
        apply hw0
        rw [hdec, List.isEmpty_iff.1 hemp]
        rfl
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hsmall : k.basis.length ≤ leafDim
      · simp only [hsmall, ↓reduceIte] at hb
        exact hwalk _ hb
      simp only [hsmall, ↓reduceIte] at hb
      generalize infoChainW (c.tab v) (c.vecs.getD v #[]) D1 k W = ks at hb
      by_cases hinfo : (decide (ks.length * binomSum k.basis.length (W / ks.length) ≤ infoBudget) &&
          infoOK (c.tab v) D1 ks) = true
      · rw [ite_eq_left hinfo] at hb
        obtain ⟨-, hiok⟩ := Bridge.and_true' hinfo
        obtain ⟨hne, hcerts, hdisj⟩ := infoOK_parts hiok
        -- one certificate has at most `W / m` of its free positions in the word
        have hsum : (ks.map fun kj =>
            selCount (fun i => w.testBit (kj.free.getD i 0)) kj.basis.length 0).sum ≤ W := by
          have h1 : (ks.map fun kj =>
              selCount (fun i => w.testBit (kj.free.getD i 0)) kj.basis.length 0) =
              ks.map fun kj => (bitSet w ∩ bitSet (maskOf kj.free)).card := by
            apply List.map_congr_left
            intro kj hkj
            exact selCount_eq_inter (KOKD.of_chk (hcerts kj hkj)) w
          rw [h1]
          have h2 := disjFree_sum (bitSet w) ks 0 hdisj
          omega
        obtain ⟨kj, hkj, hcnt⟩ := exists_le_div _ ks W hne hsum
        have hkj' := KOKD.of_chk (hcerts kj hkj)
        have hdecj := kcertD_decomp hkj' ht.colhi hD1 hker
        refine foldl_compl _ (fun a : Stats2 => a.bad = 0 → G)
          (fun a kj' h hb' => h (by
            have := kenumB_mono (leafW c W v) Stats2.bad (leafW_mono c W v) kj'.basis
              (W / ks.length) 0 a
            omega)) kj (fun a ha => ?_) ks _ hkj hb
        refine kenumB_compl (leafW c W v) (fun a : Stats2 => a.bad = 0 → G)
          (fun z a hw hb' => hw (by have := leafW_mono c W v z a; omega))
          (fun i => w.testBit (kj.free.getD i 0)) kj.basis (W / ks.length) 0 0 a hcnt
          (fun a' => ?_) ha
        rw [← hdecj]
        exact hleaf a'
      rw [ite_eq_right hinfo] at hb
      generalize planFor c W v k.basis.length (D1 &&& orAll k.basis) = pl at hb
      cases pl with
      | none => exact hwalk _ hb
      | some p =>
        simp only at hb
        cases hpok : planOK (c.tab v) W p with
        | false =>
          simp only [hpok, Bool.not_false, ↓reduceIte] at hb
          exact hwalk _ hb
        | true =>
          simp only [hpok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
          have he := (planOK_parts hpok).1
          obtain ⟨g, hg, cc, hcc1, hcc2, havoid⟩ := cover_step hpok
            (fun l hl => ht.colw l hl p.e he) hwlt hwW (hker p.e he)
          have hlive : Inside w (D1 &&& orAll k.basis) :=
            inside_and hD1 (inside_orAll_basis hk ht.colhi hD1 hker)
          have hchild := domSel_sound ht.rm he hwlt hlive havoid
          have hstep : ∀ (g' : List ℕ) (cc' : ℕ) (a' : Stats2), (a'.bad = 0 → G) →
              ((fun cc st'' => exhaust c W v fuel
                (domSel c.rm v p.e ((c.tab v).rowsAt p.e).size (xorsel g' cc)
                  (D1 &&& orAll k.basis)) st'') cc' a').bad = 0 → G := by
            intro g' cc' a' h' hb'
            apply h'
            have := exhaust_mono c W v fuel
              (domSel c.rm v p.e ((c.tab v).rowsAt p.e).size (xorsel g' cc')
                (D1 &&& orAll k.basis)) a'
            simp only at hb'
            omega
          have hR : ∀ (a : Stats2) (g' : List ℕ), (a.bad = 0 → G) →
              ((loopN (fun cc st'' => exhaust c W v fuel
                (domSel c.rm v p.e ((c.tab v).rowsAt p.e).size (xorsel g' cc)
                  (D1 &&& orAll k.basis)) st'') 1 (2 ^ g'.length - 1) a).bad = 0 → G) :=
            fun a g' h => loopN_pers _ (fun a : Stats2 => a.bad = 0 → G)
              (fun cc' a' h' => hstep g' cc' a' h') _ _ _ h
          refine foldl_compl _ (fun a : Stats2 => a.bad = 0 → G) (fun a g' h => hR a g' h) g
            (fun a => ?_) p.groups _ hg hb
          refine loopN_compl _ (fun a : Stats2 => a.bad = 0 → G)
            (fun cc' a' h' => hstep g cc' a' h') cc (fun a' => ?_) _ 1 a hcc1 (by omega)
          show (exhaust c W v fuel
            (domSel c.rm v p.e ((c.tab v).rowsAt p.e).size (xorsel g cc)
              (D1 &&& orAll k.basis)) a').bad = 0 → G
          exact ih _ a' hchild

end QEDVerify.Check11
