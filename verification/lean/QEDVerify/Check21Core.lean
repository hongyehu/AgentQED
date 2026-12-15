/-
Check21: the core of one block.  If a logical operator `v` consists of qubits of the block's rows
and of outside qubits `U` (the events), then the signatures of `U` XOR to zero, and the coset
search started at the XOR of the reduced rows of `U` must report it.
-/
import QEDVerify.Check21Block

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

/-! ### XOR over a list -/

/-- `g u₁ ⊕ g u₂ ⊕ …` over a list. -/
def xorL (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: U => g u ^^^ xorL g U

theorem xorL_xor (g h : ℕ → ℕ) : ∀ U, xorL (fun u => g u ^^^ h u) U = xorL g U ^^^ xorL h U := by
  intro U
  induction U with
  | nil => show (0 : ℕ) = 0 ^^^ 0; rfl
  | cons u U ih =>
    show (g u ^^^ h u) ^^^ xorL (fun u => g u ^^^ h u) U = (g u ^^^ xorL g U) ^^^ (h u ^^^ xorL h U)
    rw [ih]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (g u).testBit i <;> cases (h u).testBit i <;> cases (xorL g U).testBit i <;>
      cases (xorL h U).testBit i <;> rfl

theorem xorL_sp {S : ℕ → Prop} {g : ℕ → ℕ} : ∀ U, (∀ u ∈ U, Sp S (g u)) → Sp S (xorL g U) := by
  intro U
  induction U with
  | nil => intro _; exact Sp.zero
  | cons u U ih =>
    intro h
    exact Sp.xor (h u List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem testBit_xorL_false {g : ℕ → ℕ} {i : ℕ} : ∀ U, (∀ u ∈ U, (g u).testBit i = false) →
    (xorL g U).testBit i = false := by
  intro U
  induction U with
  | nil => intro _; exact Nat.zero_testBit i
  | cons u U ih =>
    intro h
    show (g u ^^^ xorL g U).testBit i = false
    rw [Nat.testBit_xor, h u List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

theorem xorL_lowBits (L : ℕ) (g : ℕ → ℕ) : ∀ U,
    lowBits L (xorL g U) = xorL (fun u => lowBits L (g u)) U := by
  intro U
  induction U with
  | nil => exact lowBits_of_lt (Nat.two_pow_pos L)
  | cons u U ih =>
    show lowBits L (g u ^^^ xorL g U) = lowBits L (g u) ^^^ xorL (fun u => lowBits L (g u)) U
    rw [lowBits_xor, ih]

theorem xorL_shiftRight (L : ℕ) (g : ℕ → ℕ) : ∀ U,
    (xorL g U) >>> L = xorL (fun u => g u >>> L) U := by
  intro U
  induction U with
  | nil => exact Nat.zero_shiftRight L
  | cons u U ih =>
    show (g u ^^^ xorL g U) >>> L = (g u >>> L) ^^^ xorL (fun u => g u >>> L) U
    rw [← ih]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem fold60_xorL (K : ℕ) (g : ℕ → ℕ) : ∀ U,
    fold60 K (xorL g U) = xorL (fun u => fold60 K (g u)) U := by
  intro U
  induction U with
  | nil => exact fold60_zero K
  | cons u U ih =>
    show fold60 K (g u ^^^ xorL g U) = fold60 K (g u) ^^^ xorL (fun u => fold60 K (g u)) U
    rw [fold60_xor, ih]

theorem testBit_xorL_pow {q : ℕ} : ∀ U : List ℕ, U.Nodup →
    (xorL (fun u => 1 <<< u) U).testBit q = decide (q ∈ U) := by
  intro U
  induction U with
  | nil => intro _; simp [xorL]
  | cons u U ih =>
    intro hnd
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    show ((1 <<< u) ^^^ xorL (fun u => 1 <<< u) U).testBit q = _
    rw [Nat.testBit_xor, testBit_one_shl, ih hnd']
    by_cases h1 : q = u
    · subst h1; simp [hu]
    · simp [h1]

/-- `bz` of a bit of a XOR over a list without repeats is the sum over its elements. -/
theorem bz_xorL (g : ℕ → ℕ) (i : ℕ) : ∀ U : List ℕ, U.Nodup →
    bz ((xorL g U).testBit i) = ∑ u ∈ U.toFinset, bz ((g u).testBit i) := by
  intro U
  induction U with
  | nil => intro _; simp [xorL, bz]
  | cons u U ih =>
    intro hnd
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.1 hnd
    show bz ((g u ^^^ xorL g U).testBit i) = _
    rw [Nat.testBit_xor, bz_xor, ih hnd', List.toFinset_cons,
      Finset.sum_insert (fun h => hu (List.mem_toFinset.1 h))]

/-! ### The mask of a word is linear in the word -/

theorem maskX_add (g : ℕ → ℕ) {n : ℕ} (v w : Fin n → ZMod 2) (k : ℕ) :
    maskX g (v + w) k = maskX g v k ^^^ maskX g w k := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := testBit_maskX g (v + w) i k
  have h2 := testBit_maskX g v i k
  have h3 := testBit_maskX g w i k
  have hx : ∀ q, xAt (v + w) q = xAt v q + xAt w q := by
    intro q; unfold xAt
    by_cases h : q < n
    · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  have h4 : bz ((maskX g (v + w) k).testBit i) =
      bz ((maskX g v k).testBit i) + bz ((maskX g w k).testBit i) := by
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [hx]
    split_ifs <;> simp
  rw [Nat.testBit_xor]
  cases ha : (maskX g (v + w) k).testBit i <;> cases hb : (maskX g v k).testBit i <;>
    cases hc : (maskX g w k).testBit i <;> rw [ha, hb, hc] at h4 <;> revert h4 <;> decide

/-! ### Facts from the input test -/

theorem checkInput_parts {f : CodeFile} {sec : Sec} (h : checkInput f sec = true) :
    commOK f = true ∧ scolOK (mkPrep f sec) = true ∧ primOK (mkPrep f sec) = true ∧
      shiftOK (mkPrep f sec) = true ∧ lamOK (mkPrep f sec) = true ∧
      planesOK (mkPrep f sec) = true := by
  have h' : (commOK f && scolOK (mkPrep f sec) && primOK (mkPrep f sec) && shiftOK (mkPrep f sec) &&
      lamOK (mkPrep f sec) && planesOK (mkPrep f sec)) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem R_rows {f : CodeFile} (hc : commOK f = true) (sec : Sec) :
    ∀ r ∈ hRows f sec, r.Nodup ∧ ∀ q ∈ r, q < f.n := by
  unfold commOK at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, -⟩ := hc
  cases sec with
  | Z => exact rows_ok h1
  | X => exact rows_ok h2

theorem rowAt_rows {f : CodeFile} (hc : commOK f = true) (sec : Sec) (t : ℕ) :
    (rowAt (hRows f sec) t).Nodup ∧ ∀ q ∈ rowAt (hRows f sec) t, q < f.n := by
  unfold rowAt
  rw [List.getD_eq_getElem?_getD]
  cases h : (hRows f sec)[t]? with
  | none => exact ⟨List.nodup_nil, fun q hq => absurd hq List.not_mem_nil⟩
  | some r => exact R_rows hc sec r (List.mem_of_getElem? h)

theorem scol_facts {f : CodeFile} {sec : Sec} (h : scolOK (mkPrep f sec) = true) {q : ℕ}
    (hq : q < f.n) :
    (mkPrep f sec).scol.getD q 0 < 2 ^ (hRows f sec).length ∧
      ∀ i, i < (hRows f sec).length →
        ((mkPrep f sec).scol.getD q 0).testBit i = (rowAt (hRows f sec) i).contains q := by
  have h1 := allR_iff.1 h q hq
  simp only [Bool.and_eq_true] at h1
  obtain ⟨h2, h3⟩ := h1
  exact ⟨low_iff.1 h2, fun i hi => beq_iff_eq.1 (allR_iff.1 h3 i hi)⟩

theorem prim_facts {f : CodeFile} {sec : Sec} (h : primOK (mkPrep f sec) = true) :
    0 < (mkPrep f sec).P ∧ (mkPrep f sec).P ≤ (hRows f sec).length ∧
    (∀ t, t < (mkPrep f sec).P → ∀ q ∈ rowAt (hRows f sec) t, (mkPrep f sec).rowOf.getD q 0 = t) ∧
    (∀ q, q < f.n → (mkPrep f sec).rowOf.getD q 0 < (mkPrep f sec).P ∧
      q ∈ rowAt (hRows f sec) ((mkPrep f sec).rowOf.getD q 0)) := by
  unfold primOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, ?_, ?_⟩
  · intro t ht q hq
    exact beq_iff_eq.1 (List.all_eq_true.1 (allR_iff.1 h3 t ht) q hq)
  · intro q hq
    have h5 := allR_iff.1 h4 q hq
    simp only [Bool.and_eq_true] at h5
    exact ⟨of_decide_eq_true h5.1, List.contains_iff_mem.1 h5.2⟩

/-- The qubits of a list of distinct primary rows have no repeats. -/
theorem qs_nodup {f : CodeFile} {sec : Sec} (hc : commOK f = true)
    (hp : primOK (mkPrep f sec) = true) {B : List ℕ} (hBnd : B.Nodup)
    (hBlt : ∀ t ∈ B, t < (mkPrep f sec).P) :
    (B.flatMap (rowAt (hRows f sec))).Nodup := by
  obtain ⟨-, -, hrow, -⟩ := prim_facts hp
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (rowAt_rows hc sec t).1, ?_⟩
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.1 hBnd)
  intro a b ha hb hab
  show List.Disjoint (rowAt (hRows f sec) a) (rowAt (hRows f sec) b)
  rw [List.disjoint_left]
  intro q hqa hqb
  exact hab ((hrow a (hBlt a ha) q hqa).symm.trans (hrow b (hBlt b hb) q hqb))

end QEDVerify.Check21
