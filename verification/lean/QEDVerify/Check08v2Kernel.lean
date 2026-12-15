/-
Verified checker, generation 2: kernel certificates (C8-R6 (b), C8-R12).

`kcert_decomp`: if the certificate `k` passes `chkCert` for the slice `t`, then every slice word
`T` is determined by its syndrome on the cells of `k` up to the kernel basis:

  mask(T) = (solveK(syndrome of T) restricted to the non-free positions) + Σ basis[i]
            over the `i` with `free[i] ∈ T`.

So the words with a given syndrome on these cells are among the `2^dim` sums that `kenum`
visits (`kenum_compl`), and for the syndrome zero and all cells (the single-slice active sets)
they are the sums of basis vectors, one vector for each free position at which the word has a
qubit.  With `m` certificates whose free positions are disjoint, a word of weight `≤ W` has at
most `W / m` qubits at the free positions of one of them (`free_count_le`, `exists_le_div`), so
it is among the sums of at most `W / m` vectors that `kenumB` visits (`kenumB_compl`).  Also
here: the bit list of a mask (`bitsDesc`) and the chunked bit count (`popcChunks_le`).
-/
import QEDVerify.Check08Search
import QEDVerify.Check08v2Def

namespace QEDVerify.Check08v2

open QEDVerify QEDVerify.Check08
open QEDVerify.Check08.Bridge (bz bz_xor bz_inj)

/-! ### Sums over `ZMod 2` -/

theorem bz_false : bz false = 0 := rfl
theorem bz_true : bz true = 1 := rfl

theorem bz_and (p q : Bool) : bz (p && q) = bz p * bz q := by
  cases p <;> cases q <;> decide

/-- Bit `b` of the syndrome in cell `e` of the slice word with mask `w`. -/
def S (t : SliceTab) (w e b : ℕ) : ZMod 2 :=
  ∑ l ∈ Finset.range t.nQ, bz (w.testBit l) * bz ((t.c l e).testBit b)

theorem S_xor (t : SliceTab) (w w' e b : ℕ) : S t (w ^^^ w') e b = S t w e b + S t w' e b := by
  unfold S
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [Nat.testBit_xor, bz_xor, add_mul]

theorem foldl_xor_if_bit (g : ℕ → ℕ) (p : ℕ → Bool) (c : ℕ) : ∀ (n a : ℕ),
    bz (((List.range n).foldl (fun a b => if p b then a ^^^ g b else a) a).testBit c) =
      bz (a.testBit c) + ∑ b ∈ Finset.range n, bz (p b) * bz ((g b).testBit c) := by
  intro n
  induction n with
  | zero =>
    intro a
    simp
  | succ n ih =>
    intro a
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← add_assoc, ← ih a]
    simp only [List.foldl_cons, List.foldl_nil]
    cases hp : p n with
    | true =>
      simp only [↓reduceIte]
      rw [Nat.testBit_xor, bz_xor, bz_true, one_mul]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bz_false, zero_mul, add_zero]

theorem sigMask_bit (t : SliceTab) (w e b : ℕ) :
    bz ((sigMask t w e).testBit b) = S t w e b := by
  unfold sigMask S
  rw [foldl_xor_if_bit (fun l => t.c l e) (fun l => w.testBit l) b t.nQ 0, Nat.zero_testBit,
    bz_false, zero_add]

theorem sigCell_sum (t : SliceTab) (e b : ℕ) : ∀ T : List ℕ,
    bz ((sigCell t T e).testBit b) = (T.map fun l => bz ((t.c l e).testBit b)).sum := by
  intro T
  induction T with
  | nil =>
    rw [sigCell_nil, Nat.zero_testBit]
    rfl
  | cons x r ih =>
    rw [sigCell_cons, Nat.testBit_xor, bz_xor, ih, List.map_cons, List.sum_cons]

theorem sigCell_bit (t : SliceTab) (T : List ℕ) (hnd : T.Nodup) (hT : ∀ l ∈ T, l < t.nQ)
    (e b : ℕ) : bz ((sigCell t T e).testBit b) = S t (maskOf T) e b := by
  rw [sigCell_sum, ← List.sum_toFinset _ hnd]
  unfold S
  have h1 : ∀ l ∈ Finset.range t.nQ,
      bz ((maskOf T).testBit l) * bz ((t.c l e).testBit b) =
        if l ∈ T.toFinset then bz ((t.c l e).testBit b) else 0 := by
    intro l _
    by_cases hl : l ∈ T
    · rw [(Bridge.testBit_maskOf T l).2 hl, bz_true, one_mul, ite_eq_left (List.mem_toFinset.2 hl)]
    · have h2 : (maskOf T).testBit l = false := by
        cases h3 : (maskOf T).testBit l with
        | false => rfl
        | true => exact absurd ((Bridge.testBit_maskOf T l).1 h3) hl
      rw [h2, bz_false, zero_mul, ite_eq_right (fun h => hl (List.mem_toFinset.1 h))]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l
  rw [Finset.mem_inter, Finset.mem_range, List.mem_toFinset]
  exact ⟨fun h => ⟨hT l h, h⟩, fun h => h.2⟩

/-! ### Sums of selected basis vectors -/

/-- `acc` plus the entries `bs[j]` with `sel (i + j)`. -/
def xorSelL : List ℕ → (ℕ → Bool) → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | b :: bs, sel, i, acc => xorSelL bs sel (i + 1) (if sel i then acc ^^^ b else acc)

theorem xorSelL_acc (sel : ℕ → Bool) : ∀ (bs : List ℕ) (i acc : ℕ),
    xorSelL bs sel i acc = acc ^^^ xorSelL bs sel i 0 := by
  intro bs
  induction bs with
  | nil =>
    intro i acc
    simp [xorSelL]
  | cons b bs ih =>
    intro i acc
    simp only [xorSelL]
    cases sel i with
    | true =>
      simp only [↓reduceIte]
      rw [ih (i + 1) (acc ^^^ b), ih (i + 1) (0 ^^^ b), Nat.zero_xor, Nat.xor_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) acc

theorem xorSelL_bit (sel : ℕ → Bool) (x : ℕ) : ∀ (bs : List ℕ) (i acc : ℕ),
    bz ((xorSelL bs sel i acc).testBit x) =
      bz (acc.testBit x) +
        ∑ j ∈ Finset.range bs.length, bz (sel (i + j)) * bz ((bs.getD j 0).testBit x) := by
  intro bs
  induction bs with
  | nil =>
    intro i acc
    simp [xorSelL]
  | cons b bs ih =>
    intro i acc
    simp only [xorSelL]
    rw [ih (i + 1), List.length_cons, Finset.sum_range_succ']
    have h1 : ∀ j ∈ Finset.range bs.length,
        bz (sel (i + 1 + j)) * bz ((bs.getD j 0).testBit x) =
          bz (sel (i + (j + 1))) * bz (((b :: bs).getD (j + 1) 0).testBit x) := by
      intro j _
      rw [show i + 1 + j = i + (j + 1) by omega]
      rfl
    rw [Finset.sum_congr rfl h1]
    have h2 : bz ((if sel i = true then acc ^^^ b else acc).testBit x) =
        bz (acc.testBit x) + bz (sel (i + 0)) * bz (((b :: bs).getD 0 0).testBit x) := by
      show _ = bz (acc.testBit x) + bz (sel i) * bz (b.testBit x)
      cases sel i with
      | true =>
        simp only [↓reduceIte]
        rw [Nat.testBit_xor, bz_xor, bz_true, one_mul]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bz_false, zero_mul, add_zero]
    rw [h2]
    ring

theorem S_xorSelL (t : SliceTab) (e b : ℕ) (sel : ℕ → Bool) : ∀ (bs : List ℕ) (i acc : ℕ),
    (∀ j, j < bs.length → S t (bs.getD j 0) e b = 0) →
      S t (xorSelL bs sel i acc) e b = S t acc e b := by
  intro bs
  induction bs with
  | nil =>
    intro i acc _
    rfl
  | cons x bs ih =>
    intro i acc h
    simp only [xorSelL]
    rw [ih (i + 1) _ (fun j hj => h (j + 1) (by rw [List.length_cons]; omega))]
    cases sel i with
    | true =>
      simp only [↓reduceIte]
      have h0' : S t x e b = 0 := h 0 (by rw [List.length_cons]; omega)
      rw [S_xor, h0', add_zero]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### `solveK` as a sum -/

theorem solveK_fold (t : SliceTab) (k : KCert) (s : ℕ → ℕ) (c : ℕ) : ∀ (cells : List ℕ) (a : ℕ),
    bz ((cells.foldl (fun a e =>
        (List.range (t.rowsAt e).size).foldl
          (fun a b => if (s e).testBit b then a ^^^ (k.dualT.getD e #[]).getD b 0 else a) a)
        a).testBit c) =
      bz (a.testBit c) +
        (cells.map fun e => ∑ b ∈ Finset.range (t.rowsAt e).size,
          bz ((s e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit c)).sum := by
  intro cells
  induction cells with
  | nil =>
    intro a
    simp
  | cons e r ih =>
    intro a
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons,
      foldl_xor_if_bit (fun b => (k.dualT.getD e #[]).getD b 0) (fun b => (s e).testBit b) c,
      add_assoc]

theorem solveK_bit (t : SliceTab) (k : KCert) (s : ℕ → ℕ) (c : ℕ) :
    bz ((solveK t k s).testBit c) =
      (k.cells.map fun e => ∑ b ∈ Finset.range (t.rowsAt e).size,
        bz ((s e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit c)).sum := by
  unfold solveK
  rw [solveK_fold, Nat.zero_testBit, bz_false, zero_add]

theorem list_sum_comm (g : ℕ → ℕ → ZMod 2) (n : ℕ) : ∀ cells : List ℕ,
    (cells.map fun e => ∑ l ∈ Finset.range n, g e l).sum =
      ∑ l ∈ Finset.range n, (cells.map fun e => g e l).sum := by
  intro cells
  induction cells with
  | nil => simp
  | cons e r ih =>
    rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [List.map_cons, List.sum_cons]

/-! ### What `chkCert` gives -/

structure KOK (t : SliceTab) (k : KCert) : Prop where
  cellsE : ∀ e ∈ k.cells, e < t.E
  len : k.basis.length = k.free.length
  nfhi : k.nf >>> t.nQ = 0
  nfbit : ∀ l, l < t.nQ → (k.nf.testBit l = true ↔ l ∉ k.free)
  freelt : ∀ i, i < k.basis.length → k.free.getD i 0 < t.nQ
  bhi : ∀ i, i < k.basis.length → k.basis.getD i 0 >>> t.nQ = 0
  bfree : ∀ i j, i < k.basis.length → j < k.basis.length →
    ((k.basis.getD i 0).testBit (k.free.getD j 0) = true ↔ i = j)
  bker : ∀ i, i < k.basis.length → ∀ e ∈ k.cells, sigMask t (k.basis.getD i 0) e = 0
  dual : ∀ l, l < t.nQ → k.nf.testBit l = true →
    solveK t k (fun e => t.c l e) &&& k.nf = 1 <<< l

theorem KOK.of_chk {t : SliceTab} {k : KCert} (h : chkCert t k = true) : KOK t k := by
  unfold chkCert at h
  obtain ⟨h5, hF⟩ := Bridge.and_true' h
  obtain ⟨h4, hE⟩ := Bridge.and_true' h5
  obtain ⟨h3, hD⟩ := Bridge.and_true' h4
  obtain ⟨h2, hC⟩ := Bridge.and_true' h3
  obtain ⟨hA, hB⟩ := Bridge.and_true' h2
  have hE' := fun i hi => Bridge.allR_iff.1 hE i hi
  refine ⟨?_, beq_iff_eq.1 hB, beq_iff_eq.1 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.1 hA e he)
  · intro l hl
    have h6 : k.nf.testBit l = !k.free.contains l := beq_iff_eq.1 (Bridge.allR_iff.1 hD l hl)
    rw [h6]
    cases hcon : k.free.contains l with
    | true =>
      have hm : l ∈ k.free := List.contains_iff_mem.1 hcon
      simp [hm]
    | false =>
      have hm : l ∉ k.free := fun hm => by
        rw [List.contains_iff_mem.2 hm] at hcon
        exact Bool.noConfusion hcon
      simp [hm]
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
    exact beq_iff_eq.1 (List.all_eq_true.1 h6 e he)
  · intro l hl hnf
    exact beq_iff_eq.1 (Bridge.not_or (Bridge.allR_iff.1 hF l hl) hnf)

theorem getD_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : ∃ i, i < l.length ∧ l.getD i 0 = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi]⟩

/-! ### The decomposition -/

/-- **Every slice word is `solveK` of its syndrome plus a sum of basis vectors.** -/
theorem kcert_decomp {t : SliceTab} {k : KCert} (hk : KOK t k) (T : List ℕ) (hnd : T.Nodup)
    (hT : ∀ l ∈ T, l < t.nQ) (s : ℕ → ℕ) (hs : ∀ e ∈ k.cells, s e = sigCell t T e) :
    maskOf T =
      xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
        (solveK t k s &&& k.nf) := by
  -- `z`: the word reduced by the basis
  have hXbit : ∀ x, bz ((xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
      (maskOf T)).testBit x) = bz ((maskOf T).testBit x) +
        ∑ j ∈ Finset.range k.basis.length, bz ((maskOf T).testBit (k.free.getD j 0)) *
          bz ((k.basis.getD j 0).testBit x) := by
    intro x
    rw [xorSelL_bit]
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.zero_add]
  -- (1) no bit at or above `nQ`
  have hhi : ∀ x, t.nQ ≤ x → (xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
      (maskOf T)).testBit x = false := by
    intro x hx
    apply bz_inj
    rw [hXbit, bz_false]
    have h1 : (maskOf T).testBit x = false := by
      cases h2 : (maskOf T).testBit x with
      | false => rfl
      | true =>
        have h3 := hT x ((Bridge.testBit_maskOf T x).1 h2)
        omega
    rw [h1, bz_false, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Bridge.testBit_of_shiftRight_zero (hk.bhi j (Finset.mem_range.1 hj)) hx, bz_false, mul_zero]
  -- (2) no bit at a free position
  have hfree : ∀ x, x < t.nQ → k.nf.testBit x = false →
      (xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
        (maskOf T)).testBit x = false := by
    intro x hx hnf
    have hmem : x ∈ k.free := by
      by_contra hcon
      rw [(hk.nfbit x hx).2 hcon] at hnf
      exact Bool.noConfusion hnf
    obtain ⟨j0, hj0, rfl⟩ := getD_of_mem hmem
    rw [← hk.len] at hj0
    apply bz_inj
    rw [hXbit, bz_false, Finset.sum_eq_single j0]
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
  -- (3) the syndrome on the cells of the certificate
  have hS : ∀ e ∈ k.cells, ∀ b, bz ((s e).testBit b) =
      S t (xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0 (maskOf T)) e b := by
    intro e he b
    rw [S_xorSelL t e b _ _ 0 _ (fun j hj => by
      rw [← sigMask_bit, hk.bker j hj e he, Nat.zero_testBit, bz_false]), hs e he,
      sigCell_bit t T hnd hT]
  -- (4) the bits at the non-free positions
  have hnf : ∀ x, x < t.nQ → k.nf.testBit x = true →
      (solveK t k s).testBit x =
        (xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0 (maskOf T)).testBit x := by
    intro x hx hx'
    apply bz_inj
    rw [solveK_bit]
    have h1 : (k.cells.map fun e => ∑ b ∈ Finset.range (t.rowsAt e).size,
        bz ((s e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x)) =
        k.cells.map fun e => ∑ l ∈ Finset.range t.nQ,
          bz ((xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
            (maskOf T)).testBit l) *
          ∑ b ∈ Finset.range (t.rowsAt e).size,
            bz ((t.c l e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x) := by
      apply List.map_congr_left
      intro e he
      have h2 : ∀ b ∈ Finset.range (t.rowsAt e).size,
          bz ((s e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x) =
            ∑ l ∈ Finset.range t.nQ,
              bz ((xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
                (maskOf T)).testBit l) *
              (bz ((t.c l e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x)) := by
        intro b _
        rw [hS e he b]
        unfold S
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
    rw [h1, list_sum_comm]
    have h3 : ∀ l ∈ Finset.range t.nQ,
        (k.cells.map fun e =>
          bz ((xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
            (maskOf T)).testBit l) *
          ∑ b ∈ Finset.range (t.rowsAt e).size,
            bz ((t.c l e).testBit b) * bz (((k.dualT.getD e #[]).getD b 0).testBit x)).sum =
        if l = x then bz ((xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
            (maskOf T)).testBit x) else 0 := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      rw [List.sum_map_mul_left, ← solveK_bit t k (fun e => t.c l e) x]
      cases hz : (xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0
          (maskOf T)).testBit l with
      | false =>
        rw [bz_false, zero_mul]
        by_cases hlx : l = x
        · rw [ite_eq_left hlx, ← hlx, hz, bz_false]
        · rw [ite_eq_right hlx]
      | true =>
        have hnfl : k.nf.testBit l = true := by
          cases h4 : k.nf.testBit l with
          | true => rfl
          | false =>
            rw [hfree l hl' h4] at hz
            exact Bool.noConfusion hz
        have h5 : (solveK t k (fun e => t.c l e)).testBit x = decide (l = x) := by
          have h6 := congrArg (fun y => y.testBit x) (hk.dual l hl' hnfl)
          simp only [Nat.testBit_and, hx', Bool.and_true] at h6
          rw [h6, Nat.one_shiftLeft, Nat.testBit_two_pow]
        rw [h5, bz_true, one_mul]
        by_cases hlx : l = x
        · rw [ite_eq_left hlx, decide_eq_true hlx, ← hlx, hz]
        · rw [ite_eq_right hlx, decide_eq_false hlx, bz_false]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq' (Finset.range t.nQ) x,
      ite_eq_left (Finset.mem_range.2 hx)]
  -- (5) the reduced word is `solveK` on the non-free positions
  have hz : xorSelL k.basis (fun i => (maskOf T).testBit (k.free.getD i 0)) 0 (maskOf T) =
      solveK t k s &&& k.nf := by
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_and]
    by_cases hx : x < t.nQ
    · cases hx' : k.nf.testBit x with
      | true => rw [Bool.and_true, hnf x hx hx']
      | false => rw [Bool.and_false, hfree x hx hx']
    · have hx2 : t.nQ ≤ x := Nat.le_of_not_lt hx
      rw [hhi x hx2, Bridge.testBit_of_shiftRight_zero hk.nfhi hx2, Bool.and_false]
  -- (6) add the selected basis vectors back
  rw [← hz, xorSelL_acc _ k.basis 0 (maskOf T),
    xorSelL_acc _ k.basis 0 (maskOf T ^^^ _), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ### Enumerating the sums -/

theorem kenum_pers {α : Type} (leaf : ℕ → α → α) (R : α → Prop)
    (hleaf : ∀ z a, R a → R (leaf z a)) :
    ∀ (bs : List ℕ) (acc : ℕ) (st : α), R st → R (kenum leaf bs acc st) := by
  intro bs
  induction bs with
  | nil =>
    intro acc st h
    simp only [kenum]
    exact hleaf _ _ h
  | cons b bs ih =>
    intro acc st h
    simp only [kenum]
    exact ih _ _ (ih _ _ h)

/-- `kenum` calls the leaf function on every sum of a subfamily. -/
theorem kenum_compl {α : Type} (leaf : ℕ → α → α) (Wt : α → Prop)
    (hpers : ∀ z a, Wt a → Wt (leaf z a)) (sel : ℕ → Bool) :
    ∀ (bs : List ℕ) (i acc : ℕ) (st : α), (∀ a, Wt (leaf (xorSelL bs sel i acc) a)) →
      Wt (kenum leaf bs acc st) := by
  intro bs
  induction bs with
  | nil =>
    intro i acc st h
    simp only [kenum]
    exact h st
  | cons b bs ih =>
    intro i acc st h
    simp only [kenum]
    simp only [xorSelL] at h
    cases hs : sel i with
    | true =>
      rw [hs] at h
      exact ih (i + 1) (acc ^^^ b) _ h
    | false =>
      rw [hs] at h
      exact kenum_pers leaf Wt hpers bs _ _ (ih (i + 1) acc st h)

theorem xorSelL_append (sel : ℕ → Bool) : ∀ (pre rest : List ℕ) (i acc : ℕ),
    xorSelL (pre ++ rest) sel i acc = xorSelL rest sel (i + pre.length) (xorSelL pre sel i acc) := by
  intro pre
  induction pre with
  | nil =>
    intro rest i acc
    rfl
  | cons b bs ih =>
    intro rest i acc
    simp only [List.cons_append, xorSelL, List.length_cons]
    rw [ih, show i + 1 + bs.length = i + (bs.length + 1) by omega]

/-! ### Sums of few basis vectors -/

/-- The number of `j` with `i ≤ j < i + n` that are selected. -/
def selCount (sel : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => (if sel i = true then 1 else 0) + selCount sel n (i + 1)

theorem xorSelL_of_count_zero (sel : ℕ → Bool) : ∀ (bs : List ℕ) (i acc : ℕ),
    selCount sel bs.length i = 0 → xorSelL bs sel i acc = acc := by
  intro bs
  induction bs with
  | nil =>
    intro i acc _
    rfl
  | cons b bs ih =>
    intro i acc h
    simp only [List.length_cons, selCount] at h
    have hs : sel i = false := by
      cases hsi : sel i with
      | false => rfl
      | true =>
        rw [hsi] at h
        simp at h
    simp only [xorSelL]
    rw [hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply ih
    omega

theorem kenumB_pers {α : Type} (leaf : ℕ → α → α) (R : α → Prop)
    (hleaf : ∀ z a, R a → R (leaf z a)) :
    ∀ (bs : List ℕ) (m acc : ℕ) (st : α), R st → R (kenumB leaf bs m acc st) := by
  intro bs
  induction bs with
  | nil =>
    intro m acc st h
    simp only [kenumB]
    exact hleaf _ _ h
  | cons b bs ih =>
    intro m acc st h
    cases m with
    | zero =>
      simp only [kenumB]
      exact hleaf _ _ h
    | succ m =>
      simp only [kenumB]
      exact ih _ _ _ (ih _ _ _ h)

/-- `kenumB` calls the leaf function on every sum of at most `m` entries. -/
theorem kenumB_compl {α : Type} (leaf : ℕ → α → α) (Wt : α → Prop)
    (hpers : ∀ z a, Wt a → Wt (leaf z a)) (sel : ℕ → Bool) :
    ∀ (bs : List ℕ) (m i acc : ℕ) (st : α), selCount sel bs.length i ≤ m →
      (∀ a, Wt (leaf (xorSelL bs sel i acc) a)) → Wt (kenumB leaf bs m acc st) := by
  intro bs
  induction bs with
  | nil =>
    intro m i acc st _ h
    simp only [kenumB]
    exact h st
  | cons b bs ih =>
    intro m i acc st hc h
    cases m with
    | zero =>
      rw [xorSelL_of_count_zero sel (b :: bs) i acc (by omega)] at h
      simp only [kenumB]
      exact h st
    | succ m =>
      simp only [kenumB]
      simp only [List.length_cons, selCount] at hc
      simp only [xorSelL] at h
      cases hs : sel i with
      | true =>
        rw [hs] at h hc
        simp only [↓reduceIte] at h hc
        exact ih m (i + 1) (acc ^^^ b) _ (by omega) h
      | false =>
        rw [hs] at h hc
        simp only [Bool.false_eq_true, ↓reduceIte] at h hc
        exact kenumB_pers leaf Wt hpers bs _ _ _ (ih (m + 1) (i + 1) acc st (by omega) h)

/-- The number of selected basis vectors is the number of free positions with a qubit. -/
theorem selCount_free (p : ℕ → Bool) : ∀ (fr pre : List ℕ),
    selCount (fun i => p ((pre ++ fr).getD i 0)) fr.length pre.length = (fr.filter p).length := by
  intro fr
  induction fr with
  | nil =>
    intro pre
    rfl
  | cons q fr ih =>
    intro pre
    have h1 : (pre ++ q :: fr).getD pre.length 0 = q := by
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      rfl
    have h2 := ih (pre ++ [q])
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at h2
    simp only [List.length_cons, selCount]
    rw [h1, h2, List.filter_cons]
    cases p q with
    | true =>
      simp only [↓reduceIte, List.length_cons]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

theorem length_filter_flatMap {β : Type} (g : β → List ℕ) (p : ℕ → Bool) : ∀ ks : List β,
    ((ks.flatMap g).filter p).length = (ks.map fun k => ((g k).filter p).length).sum := by
  intro ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

theorem length_mul_le_sum {β : Type} (g : β → ℕ) (c : ℕ) : ∀ ks : List β,
    (∀ k ∈ ks, c ≤ g k) → ks.length * c ≤ (ks.map g).sum := by
  intro ks
  induction ks with
  | nil =>
    intro _
    simp
  | cons k ks ih =>
    intro h
    rw [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    have h1 := h k List.mem_cons_self
    have h2 := ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    omega

/-- Some entry is at most the average. -/
theorem exists_le_div {β : Type} (g : β → ℕ) (ks : List β) (W : ℕ) (hne : ks ≠ [])
    (hsum : (ks.map g).sum ≤ W) : ∃ k ∈ ks, g k ≤ W / ks.length := by
  by_contra hcon
  have hall : ∀ k ∈ ks, W / ks.length + 1 ≤ g k := by
    intro k hk
    by_contra hlt
    exact hcon ⟨k, hk, by omega⟩
  have h1 := length_mul_le_sum g _ ks hall
  have hpos : 0 < ks.length := List.length_pos_iff.2 hne
  have h2 := Nat.lt_mul_div_succ W hpos
  omega

/-- Disjoint free positions: the numbers of qubits of a word at the free positions of the
certificates add up to at most the weight of the word. -/
theorem free_count_le {β : Type} (g : β → List ℕ) (ks : List β)
    (hnd : (ks.flatMap g).Nodup) (T : List ℕ) :
    (ks.map fun k => ((g k).filter fun q => (maskOf T).testBit q).length).sum ≤ T.length := by
  rw [← length_filter_flatMap]
  apply List.Subperm.length_le
  apply List.subperm_of_subset (hnd.filter _)
  intro q hq
  exact (Bridge.testBit_maskOf T q).1 (List.mem_filter.1 hq).2

/-! ### The bits of a mask as a list -/

theorem bitsDesc_spec : ∀ (f z : ℕ), z < 2 ^ f →
    (∀ i, i ∈ bitsDesc f z ↔ z.testBit i = true) ∧ (bitsDesc f z).Nodup := by
  intro f
  induction f with
  | zero =>
    intro z hz
    have hz0 : z = 0 := by
      rw [Nat.pow_zero] at hz
      omega
    subst hz0
    refine ⟨fun i => ?_, List.nodup_nil⟩
    simp [bitsDesc]
  | succ f ih =>
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨fun i => ?_, ?_⟩
      · simp [bitsDesc]
      · simp [bitsDesc]
    · have hb : z.log2 < f + 1 := (Nat.log2_lt hz0).2 hz
      have hk : z.testBit z.log2 = true := Nat.testBit_log2 hz0
      have hlt : z ^^^ (1 <<< z.log2) < 2 ^ f := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        by_cases hik : i = z.log2
        · rw [hik]
          exact testBit_clear_self hk
        · rw [testBit_clear_ne (fun h => hik h.symm)]
          apply Nat.testBit_lt_two_pow
          have h1 : z < 2 ^ (z.log2 + 1) := (Nat.log2_lt hz0).1 (Nat.lt_succ_self _)
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨h1, h2⟩ := ih _ hlt
      have hdef : bitsDesc (f + 1) z = z.log2 :: bitsDesc f (z ^^^ (1 <<< z.log2)) := by
        simp only [bitsDesc, hz0, ↓reduceIte]
      rw [hdef]
      refine ⟨fun i => ?_, ?_⟩
      · rw [List.mem_cons, h1]
        by_cases hik : i = z.log2
        · rw [hik]
          exact ⟨fun _ => hk, fun _ => Or.inl rfl⟩
        · rw [testBit_clear_ne (fun h => hik h.symm)]
          exact ⟨fun h => h.resolve_left hik, Or.inr⟩
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, h2⟩
        have h3 := (h1 _).1 hmem
        rw [testBit_clear_self hk] at h3
        exact Bool.noConfusion h3

/-- The bit list of the mask of a slice word is the word, up to order. -/
theorem bitsDesc_maskOf (T : List ℕ) (hnd : T.Nodup) (n : ℕ) (hT : ∀ l ∈ T, l < n) :
    (bitsDesc (n + 1) (maskOf T)).Perm T := by
  have hlt : maskOf T < 2 ^ (n + 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases h : (maskOf T).testBit i with
    | false => rfl
    | true =>
      have h1 := hT i ((Bridge.testBit_maskOf T i).1 h)
      omega
  obtain ⟨h1, h2⟩ := bitsDesc_spec (n + 1) (maskOf T) hlt
  apply (List.perm_ext_iff_of_nodup h2 hnd).2
  intro i
  rw [h1, Bridge.testBit_maskOf]

/-! ### Counting bits in chunks -/

theorem bitSet_mod (x k : ℕ) : bitSet (x % 2 ^ k) = (bitSet x).filter (fun i => i < k) := by
  ext i
  rw [Finset.mem_filter, mem_bitSet, mem_bitSet, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi]

theorem card_bitSet_split (x k : ℕ) :
    (bitSet (x % 2 ^ k)).card + (bitSet (x >>> k)).card = (bitSet x).card := by
  have h1 : (bitSet (x >>> k)).card = ((bitSet x).filter (fun i => ¬ i < k)).card := by
    apply Finset.card_bij (fun i _ => i + k)
    · intro i hi
      rw [mem_bitSet, Nat.testBit_shiftRight] at hi
      rw [Finset.mem_filter, mem_bitSet, Nat.add_comm]
      exact ⟨hi, by omega⟩
    · intro i _ j _ h
      omega
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      refine ⟨j - k, ?_, by omega⟩
      rw [mem_bitSet, Nat.testBit_shiftRight, show k + (j - k) = j by omega]
      exact mem_bitSet.1 hj1
  rw [bitSet_mod, h1]
  exact Finset.card_filter_add_card_filter_not (s := bitSet x) (fun i => i < k)

theorem popTab_le (i : ℕ) : popTab.getD i 0 ≤ (bitSet i).card := by
  unfold popTab
  by_cases hi : i < 65536
  · rw [getD_ofFn _ hi]
    exact popc_le_card 17 i
  · have h : (Array.ofFn (n := 65536) fun i => popc 17 i.val).getD i 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, hi]
    rw [h]
    exact Nat.zero_le _

theorem pop48_le (x : ℕ) : pop48 x ≤ (bitSet x).card := by
  unfold pop48
  have h1 := popTab_le (x % 65536)
  have h2 := popTab_le ((x >>> 16) % 65536)
  have h3 := popTab_le (x >>> 32)
  have h4 := card_bitSet_split x 16
  have h5 := card_bitSet_split (x >>> 16) 16
  have e2 : x >>> 16 >>> 16 = x >>> 32 := by rw [← Nat.shiftRight_add]
  have e1 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [e1] at h4 h5
  rw [e2] at h5
  omega

theorem popcChunks_le : ∀ (f w acc : ℕ), popcChunks f w acc ≤ acc + (bitSet w).card := by
  intro f
  induction f with
  | zero =>
    intro w acc
    simp only [popcChunks]
    omega
  | succ f ih =>
    intro w acc
    simp only [popcChunks]
    split
    · omega
    · have h1 := ih (w >>> 48) (acc + pop48 (w % 281474976710656))
      have h2 := pop48_le (w % 281474976710656)
      have h3 := card_bitSet_split w 48
      have e1 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
      rw [e1] at h3
      omega

/-- The mask of a duplicate-free list has as many bits as the list has entries. -/
theorem card_bitSet_maskOf (T : List ℕ) (hnd : T.Nodup) : (bitSet (maskOf T)).card = T.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  apply congrArg
  ext i
  rw [mem_bitSet, Bridge.testBit_maskOf, List.mem_toFinset]

end QEDVerify.Check08v2
