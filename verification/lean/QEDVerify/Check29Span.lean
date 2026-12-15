/-
Verified checker for the "patch cover" search: spans of bit masks under XOR, and the echelon
elimination `St.add` of `Check29Def`.

* `Sp S x` — `x` is a XOR of elements of `S`.
* `reduce_sp`, `Inv`, `add_inv`, `add_mem`, `foldl_add` — every row presented to an elimination
  that did not fail is a XOR of its pivots and outputs; a pivot stored at index `j` has leading
  bit `off + j`; the outputs are below `2 ^ off`.
* `ech_low` — a XOR of pivots that is below `2 ^ (off + c)` is a XOR of the pivots with index
  below `c` (the pivots have distinct leading bits).
* `vecOf` — the vector of `F₂^n` with the bits of a mask; `sp_vecOf_mem`.
-/
import QEDVerify.Check29Def
import QEDVerify.Basic

namespace QEDVerify.Check29

open QEDVerify

/-! ### Booleans and XOR -/

theorem and_true' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  revert h
  revert a b
  decide

theorem xor_xor_cancel (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor3 (p row red : ℕ) : p ^^^ ((row ^^^ p) ^^^ red) = row ^^^ red := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  cases p.testBit i <;> cases row.testBit i <;> cases red.testBit i <;> rfl

theorem xor_swap (a y z : ℕ) : a ^^^ (y ^^^ z) = y ^^^ (a ^^^ z) := by
  rw [← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_comm a y]

theorem allR_iff {n : ℕ} {p : ℕ → Bool} : allR n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allR
  rw [List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.2 hi), fun h i hi => h i (List.mem_range.1 hi)⟩

theorem low_iff {off x : ℕ} : low off x = true ↔ x < 2 ^ off := by
  unfold low
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · rw [h]
      exact Nat.two_pow_pos off
    · by_cases hx : x = 0
      · rw [hx]
        exact Nat.two_pow_pos off
      · exact (Nat.log2_lt hx).1 h
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((Nat.log2_lt hx).2 h)

theorem getD_ne_zero_lt {a : Array ℕ} {j : ℕ} (h : a.getD j 0 ≠ 0) : j < a.size := by
  by_contra hj
  apply h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
  rfl

theorem getD_setIfInBounds (a : Array ℕ) (i k v : ℕ) :
    (a.setIfInBounds i v).getD k 0 = if i = k ∧ i < a.size then v else a.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hik : i = k
  · by_cases hlt : i < a.size
    · rw [ite_eq_left hik, ite_eq_left hlt, ite_eq_left ⟨hik, hlt⟩]
      rfl
    · have hk : ¬k < a.size := hik ▸ hlt
      rw [ite_eq_left hik, ite_eq_right hlt, ite_eq_right (fun h => hlt h.2),
        Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
  · rw [ite_eq_right hik, ite_eq_right (fun h => hik h.1)]

theorem getD_replicate_zero (s j : ℕ) : (Array.replicate s 0).getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  by_cases h : j < s
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    rfl

/-! ### XOR-spans -/

/-- `x` is a XOR of elements of `S`. -/
inductive Sp (S : ℕ → Prop) : ℕ → Prop
  | zero : Sp S 0
  | step {a x : ℕ} : S a → Sp S x → Sp S (a ^^^ x)

namespace Sp

variable {S T : ℕ → Prop}

theorem of_mem {a : ℕ} (h : S a) : Sp S a := by
  have h1 := Sp.step h Sp.zero
  rw [Nat.xor_zero] at h1
  exact h1

theorem xor {x y : ℕ} (hx : Sp S x) (hy : Sp S y) : Sp S (x ^^^ y) := by
  induction hx with
  | zero =>
    rw [Nat.zero_xor]
    exact hy
  | step ha _ ih =>
    rw [Nat.xor_assoc]
    exact Sp.step ha ih

theorem mono (h : ∀ a, S a → T a) {x : ℕ} (hx : Sp S x) : Sp T x := by
  induction hx with
  | zero => exact Sp.zero
  | step ha _ ih => exact Sp.step (h _ ha) ih

theorem trans (h : ∀ a, S a → Sp T a) {x : ℕ} (hx : Sp S x) : Sp T x := by
  induction hx with
  | zero => exact Sp.zero
  | step ha _ ih => exact Sp.xor (h _ ha) ih

/-- A XOR of elements of a union is a XOR from one part plus a XOR from the other. -/
theorem split {x : ℕ} (hx : Sp (fun a => S a ∨ T a) x) :
    ∃ y z, Sp S y ∧ Sp T z ∧ x = y ^^^ z := by
  induction hx with
  | zero => exact ⟨0, 0, Sp.zero, Sp.zero, (Nat.xor_zero 0).symm⟩
  | @step a x ha _ ih =>
    obtain ⟨y, z, hy, hz, hxyz⟩ := ih
    rcases ha with ha | ha
    · refine ⟨a ^^^ y, z, Sp.step ha hy, hz, ?_⟩
      rw [hxyz, Nat.xor_assoc]
    · refine ⟨y, a ^^^ z, hy, Sp.step ha hz, ?_⟩
      rw [hxyz]
      exact xor_swap a y z

/-- With one more generator `p`: either `x` or `x + p` is a XOR of the old ones. -/
theorem insert_cases {p x : ℕ} (hx : Sp (fun a => S a ∨ a = p) x) :
    Sp S x ∨ Sp S (x ^^^ p) := by
  induction hx with
  | zero => exact Or.inl Sp.zero
  | @step a x ha _ ih =>
    rcases ha with ha | ha
    · rcases ih with ih | ih
      · exact Or.inl (Sp.step ha ih)
      · right
        rw [Nat.xor_assoc]
        exact Sp.step ha ih
    · rw [ha]
      rcases ih with ih | ih
      · right
        rw [Nat.xor_comm p x, xor_xor_cancel]
        exact ih
      · left
        rw [Nat.xor_comm p x]
        exact ih

theorem lt_two_pow {k : ℕ} (h : ∀ a, S a → a < 2 ^ k) {x : ℕ} (hx : Sp S x) : x < 2 ^ k := by
  induction hx with
  | zero => exact Nat.two_pow_pos k
  | step ha _ ih => exact Nat.xor_lt_two_pow (h _ ha) ih

theorem eq_zero_of_empty (h : ∀ a, ¬S a) {x : ℕ} (hx : Sp S x) : x = 0 := by
  induction hx with
  | zero => rfl
  | step ha _ _ => exact absurd ha (h _)

end Sp

/-! ### `reduce` and `St.add` -/

/-- The nonzero entries of an array of pivots. -/
def PivSet (piv : Array ℕ) : ℕ → Prop := fun a => a ≠ 0 ∧ ∃ j, piv.getD j 0 = a

/-- The pivots and the outputs of a state. -/
def Gens (st : St) : ℕ → Prop := fun a => PivSet st.piv a ∨ a ∈ st.outs

theorem reduce_sp (piv : Array ℕ) (off : ℕ) :
    ∀ (fuel row : ℕ), Sp (PivSet piv) (row ^^^ reduce piv off fuel row) := by
  intro fuel
  induction fuel with
  | zero =>
    intro row
    show Sp (PivSet piv) (row ^^^ row)
    rw [Nat.xor_self]
    exact Sp.zero
  | succ fuel ih =>
    intro row
    have hdef : reduce piv off (fuel + 1) row =
        if low off row = true then row
        else if (piv.getD (row.log2 - off) 0 == 0) = true then row
        else reduce piv off fuel (row ^^^ piv.getD (row.log2 - off) 0) := rfl
    rw [hdef]
    by_cases hl : low off row = true
    · rw [ite_eq_left hl, Nat.xor_self]
      exact Sp.zero
    · rw [ite_eq_right hl]
      by_cases hp : (piv.getD (row.log2 - off) 0 == 0) = true
      · rw [ite_eq_left hp, Nat.xor_self]
        exact Sp.zero
      · rw [ite_eq_right hp]
        have hp' : piv.getD (row.log2 - off) 0 ≠ 0 := fun h => hp (beq_iff_eq.2 h)
        have h1 := ih (row ^^^ piv.getD (row.log2 - off) 0)
        have h2 : Sp (PivSet piv) (piv.getD (row.log2 - off) 0) :=
          Sp.of_mem ⟨hp', _, rfl⟩
        have h3 := Sp.xor h2 h1
        rw [xor3] at h3
        exact h3

/-- What the proofs use about a state: a pivot stored at `j` has leading bit `off + j`, and the
outputs are below `2 ^ off`. -/
structure Inv (off : ℕ) (st : St) : Prop where
  ech : ∀ j, st.piv.getD j 0 ≠ 0 →
    2 ^ (off + j) ≤ st.piv.getD j 0 ∧ st.piv.getD j 0 < 2 ^ (off + j + 1)
  outs : ∀ o ∈ st.outs, o < 2 ^ off

theorem inv_init (off size : ℕ) : Inv off (St.init size) := by
  constructor
  · intro j hj
    exact absurd (getD_replicate_zero size j) hj
  · intro o ho
    exact absurd ho List.not_mem_nil

theorem gens_init (size : ℕ) : ∀ a, ¬Gens (St.init size) a := by
  intro a ha
  rcases ha with ⟨hne, j, hj⟩ | ha
  · have h0 : (Array.replicate size 0).getD j 0 = a := hj
    rw [getD_replicate_zero] at h0
    exact hne h0.symm
  · exact absurd ha List.not_mem_nil

/-- The row of `St.add` after reduction. -/
def rd (off : ℕ) (st : St) (row : ℕ) : ℕ := reduce st.piv off (st.piv.size + 1) row

/-- The three cases of `St.add`. -/
theorem add_cases (off : ℕ) (st : St) (row : ℕ) :
    (low off (rd off st row) = true ∧
      st.add off row = { st with outs := rd off st row :: st.outs }) ∨
    (low off (rd off st row) ≠ true ∧
      (rd off st row).log2 - off < st.piv.size ∧
      st.piv.getD ((rd off st row).log2 - off) 0 = 0 ∧
      st.add off row = { st with piv := st.piv.setIfInBounds ((rd off st row).log2 - off) (rd off st row) }) ∨
    (st.add off row = { st with bad := true }) := by
  have hdef : st.add off row =
      if low off (rd off st row) = true then
        { st with outs := rd off st row :: st.outs }
      else if (decide ((rd off st row).log2 - off < st.piv.size) &&
          st.piv.getD ((rd off st row).log2 - off) 0 == 0) = true then
        { st with piv := st.piv.setIfInBounds ((rd off st row).log2 - off) (rd off st row) }
      else { st with bad := true } := rfl
  by_cases hl : low off (rd off st row) = true
  · left
    rw [hdef, ite_eq_left hl]
    exact ⟨hl, rfl⟩
  · right
    by_cases hc : (decide ((rd off st row).log2 - off < st.piv.size) &&
        st.piv.getD ((rd off st row).log2 - off) 0 == 0) = true
    · left
      rw [hdef, ite_eq_right hl, ite_eq_left hc]
      obtain ⟨h1, h2⟩ := and_true' hc
      exact ⟨hl, of_decide_eq_true h1, beq_iff_eq.1 h2, rfl⟩
    · right
      rw [hdef, ite_eq_right hl, ite_eq_right hc]

theorem add_inv {off : ℕ} {st : St} (row : ℕ) (h : Inv off st) : Inv off (st.add off row) := by
  rcases add_cases off st row with ⟨hl, heq⟩ | ⟨hl, hlt, hz, heq⟩ | heq
  · rw [heq]
    constructor
    · exact h.ech
    · intro o ho
      rcases List.mem_cons.1 ho with ho | ho
      · rw [ho]
        exact low_iff.1 hl
      · exact h.outs o ho
  · rw [heq]
    constructor
    · intro j
      show (st.piv.setIfInBounds _ _).getD j 0 ≠ 0 → _ ∧ (st.piv.setIfInBounds _ _).getD j 0 < _
      rw [getD_setIfInBounds]
      by_cases hj : (rd off st row).log2 - off = j ∧
          (rd off st row).log2 - off < st.piv.size
      · rw [ite_eq_left hj]
        intro hne
        have hnl : ¬rd off st row < 2 ^ off := fun h' =>
          hl (low_iff.2 h')
        have hge : off ≤ (rd off st row).log2 := by
          by_contra hcon
          exact hnl ((Nat.log2_lt hne).1 (Nat.lt_of_not_le hcon))
        have hlog : (rd off st row).log2 = off + j := by
          have := hj.1
          omega
        exact (Nat.log2_eq_iff hne).1 hlog
      · rw [ite_eq_right hj]
        exact h.ech j
    · exact h.outs
  · rw [heq]
    exact ⟨h.ech, h.outs⟩

theorem add_bad {off : ℕ} {st : St} {row : ℕ} (hb : (st.add off row).bad = false) :
    st.bad = false := by
  rcases add_cases off st row with ⟨_, heq⟩ | ⟨_, _, _, heq⟩ | heq
  · rw [heq] at hb
    exact hb
  · rw [heq] at hb
    exact hb
  · rw [heq] at hb
    exact Bool.noConfusion (show true = false from hb)

/-- The pivots and outputs are kept. -/
theorem add_gens {off : ℕ} {st : St} {row : ℕ} :
    ∀ a, Gens st a → Gens (st.add off row) a := by
  intro a ha
  rcases add_cases off st row with ⟨_, heq⟩ | ⟨_, hlt, hz, heq⟩ | heq
  · rw [heq]
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (List.mem_cons_of_mem _ ha)
  · rw [heq]
    rcases ha with ⟨hne, j, hj⟩ | ha
    · left
      refine ⟨hne, j, ?_⟩
      show (st.piv.setIfInBounds _ _).getD j 0 = a
      rw [getD_setIfInBounds]
      by_cases hc : (rd off st row).log2 - off = j ∧
          (rd off st row).log2 - off < st.piv.size
      · exfalso
        rw [hc.1] at hz
        exact hne (hj.symm.trans hz)
      · rw [ite_eq_right hc]
        exact hj
    · exact Or.inr ha
  · rw [heq]
    exact ha

/-- The row presented is a XOR of the pivots and outputs afterwards, unless the state failed. -/
theorem add_mem {off : ℕ} {st : St} {row : ℕ} (hb : (st.add off row).bad = false) :
    Sp (Gens (st.add off row)) row := by
  have hred : Sp (Gens (st.add off row)) (row ^^^ rd off st row) :=
    Sp.mono (fun a ha => add_gens a (Or.inl ha)) (reduce_sp st.piv off _ row)
  have hr : Sp (Gens (st.add off row)) (rd off st row) := by
    rcases add_cases off st row with ⟨_, heq⟩ | ⟨hl, hlt, hz, heq⟩ | heq
    · rw [heq]
      exact Sp.of_mem (Or.inr List.mem_cons_self)
    · by_cases h0 : rd off st row = 0
      · rw [h0]
        exact Sp.zero
      · rw [heq]
        refine Sp.of_mem (Or.inl ⟨h0, (rd off st row).log2 - off, ?_⟩)
        show (st.piv.setIfInBounds _ _).getD _ 0 = _
        rw [getD_setIfInBounds, ite_eq_left ⟨rfl, hlt⟩]
    · rw [heq] at hb
      exact Bool.noConfusion (show true = false from hb)
  have h3 := Sp.xor hred hr
  rw [xor_xor_cancel] at h3
  exact h3

/-- If the pivots, the outputs and the row are XORs of elements of `T`, so are the pivots and
outputs afterwards. -/
theorem add_sub {off : ℕ} {st : St} {row : ℕ} {T : ℕ → Prop} (hrow : Sp T row)
    (h : ∀ a, Gens st a → Sp T a) : ∀ a, Gens (st.add off row) a → Sp T a := by
  have hr : Sp T (rd off st row) := by
    have h1 : Sp T (row ^^^ rd off st row) :=
      Sp.trans (fun a ha => h a (Or.inl ha)) (reduce_sp st.piv off _ row)
    have h2 := Sp.xor hrow h1
    rw [xor_cancel_left] at h2
    exact h2
  intro a ha
  rcases add_cases off st row with ⟨_, heq⟩ | ⟨_, hlt, hz, heq⟩ | heq
  · rw [heq] at ha
    rcases ha with ha | ha
    · exact h a (Or.inl ha)
    · rcases List.mem_cons.1 ha with ha | ha
      · rw [ha]
        exact hr
      · exact h a (Or.inr ha)
  · rw [heq] at ha
    rcases ha with ⟨hne, j, hj⟩ | ha
    · have hj' : (st.piv.setIfInBounds ((rd off st row).log2 - off) (rd off st row)).getD j 0 = a :=
        hj
      rw [getD_setIfInBounds] at hj'
      by_cases hc : (rd off st row).log2 - off = j ∧
          (rd off st row).log2 - off < st.piv.size
      · rw [ite_eq_left hc] at hj'
        rw [← hj']
        exact hr
      · rw [ite_eq_right hc] at hj'
        exact h a (Or.inl ⟨hne, j, hj'⟩)
    · exact h a (Or.inr ha)
  · rw [heq] at ha
    exact h a ha

/-! ### Folds of `St.add` -/

theorem foldl_add_inv {off : ℕ} : ∀ (L : List ℕ) (st : St), Inv off st →
    Inv off (L.foldl (St.add off) st) := by
  intro L
  induction L with
  | nil => exact fun st h => h
  | cons r L ih => exact fun st h => ih _ (add_inv r h)

theorem foldl_add {off : ℕ} : ∀ (L : List ℕ) (st : St),
    (L.foldl (St.add off) st).bad = false →
    st.bad = false ∧ (∀ a, Gens st a → Gens (L.foldl (St.add off) st) a) ∧
      ∀ r ∈ L, Sp (Gens (L.foldl (St.add off) st)) r := by
  intro L
  induction L with
  | nil =>
    intro st hb
    exact ⟨hb, fun a ha => ha, fun r hr => absurd hr List.not_mem_nil⟩
  | cons r L ih =>
    intro st hb
    obtain ⟨h1, h2, h3⟩ := ih (st.add off r) hb
    refine ⟨add_bad h1, fun a ha => h2 a (add_gens a ha), ?_⟩
    intro r' hr'
    rcases List.mem_cons.1 hr' with hr' | hr'
    · rw [hr']
      exact Sp.mono h2 (add_mem h1)
    · exact h3 r' hr'

theorem foldl_add_sub {off : ℕ} {T : ℕ → Prop} : ∀ (L : List ℕ) (st : St),
    (∀ r ∈ L, Sp T r) → (∀ a, Gens st a → Sp T a) →
    ∀ a, Gens (L.foldl (St.add off) st) a → Sp T a := by
  intro L
  induction L with
  | nil => exact fun st _ h => h
  | cons r L ih =>
    intro st hL h
    exact ih (st.add off r) (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr'))
      (add_sub (hL r List.mem_cons_self) h)

/-! ### Pivots with distinct leading bits -/

/-- The nonzero pivots with index below `c`. -/
def PivBelow (piv : Array ℕ) (c : ℕ) : ℕ → Prop := fun a => a ≠ 0 ∧ ∃ j, j < c ∧ piv.getD j 0 = a

theorem pivBelow_lt {off : ℕ} {piv : Array ℕ}
    (hech : ∀ j, piv.getD j 0 ≠ 0 → 2 ^ (off + j) ≤ piv.getD j 0 ∧ piv.getD j 0 < 2 ^ (off + j + 1))
    (c : ℕ) : ∀ a, PivBelow piv c a → a < 2 ^ (off + c) := by
  rintro a ⟨hne, j, hj, rfl⟩
  exact Nat.lt_of_lt_of_le (hech j hne).2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem ech_step {off : ℕ} {piv : Array ℕ}
    (hech : ∀ j, piv.getD j 0 ≠ 0 → 2 ^ (off + j) ≤ piv.getD j 0 ∧ piv.getD j 0 < 2 ^ (off + j + 1))
    (c : ℕ) {y : ℕ} (hy : Sp (PivBelow piv (c + 1)) y) (hlt : y < 2 ^ (off + c)) :
    Sp (PivBelow piv c) y := by
  have h1 : Sp (fun a => PivBelow piv c a ∨ a = piv.getD c 0) y := by
    apply Sp.mono _ hy
    rintro a ⟨hne, j, hj, hja⟩
    by_cases hjc : j = c
    · right
      rw [← hja, hjc]
    · left
      exact ⟨hne, j, by omega, hja⟩
  rcases Sp.insert_cases h1 with h2 | h2
  · exact h2
  · by_cases hp : piv.getD c 0 = 0
    · rw [hp, Nat.xor_zero] at h2
      exact h2
    · exfalso
      have h3 := Sp.lt_two_pow (pivBelow_lt hech c) h2
      have h4 := Nat.xor_lt_two_pow hlt h3
      rw [xor_cancel_left] at h4
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h4 (hech c hp).1)

/-- A XOR of pivots below `2 ^ (off + c)` is a XOR of pivots with index below `c`. -/
theorem ech_low {off : ℕ} {piv : Array ℕ}
    (hech : ∀ j, piv.getD j 0 ≠ 0 → 2 ^ (off + j) ≤ piv.getD j 0 ∧ piv.getD j 0 < 2 ^ (off + j + 1))
    (c : ℕ) {y : ℕ} (hy : Sp (PivSet piv) y) (hlt : y < 2 ^ (off + c)) :
    Sp (PivBelow piv c) y := by
  have gen : ∀ k, Sp (PivBelow piv (c + k)) y → Sp (PivBelow piv c) y := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro h
      apply ih
      apply ech_step hech (c + k) h
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  apply gen piv.size
  apply Sp.mono _ hy
  rintro a ⟨hne, j, hj⟩
  refine ⟨hne, j, ?_, hj⟩
  have hlt' := getD_ne_zero_lt (j := j) (by rw [hj]; exact hne)
  omega

/-! ### Masks as vectors -/

/-- The vector whose support is the set of bits of `w` below `n`. -/
def vecOf (n : ℕ) (w : ℕ) : Fin n → ZMod 2 := fun q => if w.testBit q.val then 1 else 0

theorem vecOf_zero (n : ℕ) : vecOf n 0 = 0 := by
  funext q
  show (if (0 : ℕ).testBit q.val = true then (1 : ZMod 2) else 0) = 0
  rw [Nat.zero_testBit]
  exact ite_eq_right Bool.false_ne_true

theorem vecOf_xor (n a b : ℕ) : vecOf n (a ^^^ b) = vecOf n a + vecOf n b := by
  funext q
  show (if (a ^^^ b).testBit q.val = true then (1 : ZMod 2) else 0) =
    (if a.testBit q.val = true then (1 : ZMod 2) else 0) +
      (if b.testBit q.val = true then (1 : ZMod 2) else 0)
  rw [Nat.testBit_xor]
  cases a.testBit q.val <;> cases b.testBit q.val <;> decide

theorem sp_vecOf_mem {n : ℕ} {S : ℕ → Prop} {M : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (h : ∀ a, S a → vecOf n a ∈ M) {x : ℕ} (hx : Sp S x) : vecOf n x ∈ M := by
  induction hx with
  | zero =>
    rw [vecOf_zero]
    exact Submodule.zero_mem _
  | step ha _ ih =>
    rw [vecOf_xor]
    exact Submodule.add_mem _ (h _ ha) ih

end QEDVerify.Check29
