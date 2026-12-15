/-
Soundness of the verified checker `check01`, part 1: tools shared by the other parts, the facts
about the tables that `inputOK` establishes (`Facts`), and the two kinds of configuration that
a logical operator of weight `≤ W` produces (`BadA`: two occupied slices; `BadB`: three or
more).  Parts: `Check01SoundA` (two-slice search), `Check01SoundB` (cycle search),
`Check01SoundIn` (from the input file to `Facts`), `Check01Sound` (the theorem).
-/
import QEDVerify.Check01Def
import QEDVerify.Code01

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QEDVerify.Check01

open Finset QEDVerify QEDVerify.Code01

/-! ### Bounded quantifiers and sums -/

theorem allLt_iff (n : ℕ) (p : ℕ → Bool) : allLt n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    rw [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h]; exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem anyLt_iff (n : ℕ) (p : ℕ → Bool) : anyLt n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyLt]
  | succ n ih =>
    rw [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact Or.inr ⟨i, h1, h⟩
      · rw [h1] at h; exact Or.inl h

theorem sumLt_succ (n : ℕ) (f : ℕ → ℕ) :
    sumLt (n + 1) f = if BIG ≤ sumLt n f then sumLt n f else sumLt n f + f n := rfl

/-- If one term is `≥ BIG`, so is the sum. -/
theorem sumLt_ge {n : ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i < n) (h : BIG ≤ f i) : BIG ≤ sumLt n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumLt_succ]
    by_cases hs : BIG ≤ sumLt n f
    · rw [if_pos hs]; exact hs
    · rw [if_neg hs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact absurd (ih h1) hs
      · rw [h1] at h; omega

theorem mem_iff (x : ℕ) (l : List ℕ) : mem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons y l ih => rw [mem, Bool.or_eq_true, ih, List.mem_cons, beq_iff_eq]

theorem contains_false {l : List ℕ} {x : ℕ} (h : x ∉ l) : l.contains x = false := by
  rw [Bool.eq_false_iff]
  exact fun hc => h (List.contains_iff_mem.1 hc)

theorem contains_true {l : List ℕ} {x : ℕ} (h : x ∈ l) : l.contains x = true :=
  List.contains_iff_mem.2 h

/-! ### Lists that track the odd fibres of a growing set -/

theorem toggle_nodup {l : List ℕ} (x : ℕ) (h : l.Nodup) : (toggle l x).Nodup := by
  unfold toggle
  by_cases hx : x ∈ l
  · rw [if_pos (contains_true hx)]; exact h.erase x
  · rw [if_neg (by rw [contains_false hx]; exact Bool.false_ne_true)]
    rw [List.nodup_append]
    refine ⟨h, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    exact fun hab => hx (hab ▸ ha)

theorem mem_toggle {l : List ℕ} (x y : ℕ) (h : l.Nodup) :
    y ∈ toggle l x ↔ (y ∈ l ∧ y ≠ x) ∨ (y = x ∧ x ∉ l) := by
  unfold toggle
  by_cases hx : x ∈ l
  · rw [if_pos (contains_true hx), h.mem_erase_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact ⟨h2, h1⟩
      · exact absurd hx h2
  · rw [if_neg (by rw [contains_false hx]; exact Bool.false_ne_true), List.mem_append,
      List.mem_singleton]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl ⟨h1, fun h2 => hx (h2 ▸ h1)⟩
      · exact Or.inr ⟨h1, hx⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact Or.inl h1
      · exact Or.inr h1

section OddList

variable {α : Type*} [DecidableEq α]

theorem fib_insert (f : α → ℕ) {T : Finset α} {e : α} (he : e ∉ T) (y : ℕ) :
    fib f (insert e T) y = fib f T y + if f e = y then 1 else 0 := by
  unfold fib
  rw [Finset.filter_insert]
  by_cases h : f e = y
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
    exact fun hm => he (Finset.mem_filter.1 hm).1
  · rw [if_neg h, if_neg h, Nat.add_zero]

/-- `l` lists, without repetition, the labels whose fibre in `T` is odd. -/
def OddList (f : α → ℕ) (T : Finset α) (l : List ℕ) : Prop :=
  l.Nodup ∧ ∀ y, y ∈ l ↔ y ∈ oddFib f T

theorem OddList.nil (f : α → ℕ) : OddList f ∅ [] := by
  refine ⟨List.nodup_nil, fun y => ?_⟩
  rw [mem_oddFib]
  simp [fib]

theorem OddList.insert {f : α → ℕ} {T : Finset α} {l : List ℕ} (h : OddList f T l) {e : α}
    (he : e ∉ T) : OddList f (insert e T) (toggle l (f e)) := by
  refine ⟨toggle_nodup _ h.1, fun y => ?_⟩
  rw [mem_toggle _ _ h.1, mem_oddFib, fib_insert f he, h.2, h.2, mem_oddFib, mem_oddFib]
  by_cases hy : y = f e
  · subst hy
    rw [if_pos rfl, Nat.odd_add_one, Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
    constructor
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩)
      · exact absurd rfl h2
      · exact h2
    · intro h2; exact Or.inr ⟨rfl, h2⟩
  · rw [if_neg (fun h2 => hy h2.symm), Nat.add_zero]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact h1
      · exact absurd h1 hy
    · intro h2; exact Or.inl ⟨h2, hy⟩

theorem OddList.length {f : α → ℕ} {T : Finset α} {l : List ℕ} (h : OddList f T l) :
    l.length = (oddFib f T).card := by
  rw [← List.toFinset_card_of_nodup h.1]
  congr 1
  ext y
  rw [List.mem_toFinset, h.2]

theorem OddList.mem {f : α → ℕ} {T : Finset α} {l : List ℕ} (h : OddList f T l) {y : ℕ} :
    y ∈ l ↔ Odd (fib f T y) := by
  rw [h.2, mem_oddFib]

/-- Adding a list of new elements one after the other. -/
theorem OddList.foldl {f : α → ℕ} : ∀ (es : List α) {T : Finset α} {l : List ℕ},
    OddList f T l → es.Nodup → (∀ e ∈ es, e ∉ T) →
    OddList f (T ∪ es.toFinset) ((es.map f).foldl toggle l) := by
  intro es
  induction es with
  | nil =>
    intro T l h _ _
    simpa using h
  | cons e es ih =>
    intro T l h hnd hT
    rw [List.nodup_cons] at hnd
    have h1 := h.insert (hT e (List.mem_cons_self))
    have h2 := ih h1 hnd.2 (fun x hx hm => by
      rcases Finset.mem_insert.1 hm with h3 | h3
      · exact hnd.1 (h3 ▸ hx)
      · exact hT x (List.mem_cons_of_mem _ hx) h3)
    have h3 : T ∪ (e :: es).toFinset = Insert.insert e T ∪ es.toFinset := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      tauto
    rw [h3]
    exact h2

theorem fibEven_of_oddFib_empty {f : α → ℕ} {T : Finset α} (h : oddFib f T = ∅) :
    FibEven f T := by
  intro y
  by_contra hodd
  have h1 : y ∈ oddFib f T := mem_oddFib.2 (Nat.not_even_iff_odd.1 hodd)
  rw [h] at h1
  exact Finset.notMem_empty y h1

end OddList

/-! ### Facts about the tables (established by `inputOK`, see `Check01SoundIn`) -/

structure Facts (T : Tabs) : Prop where
  Lpos : 0 < T.L
  hP : T.P = 64 * T.L
  hn : T.n = 8 * T.P
  hVV : T.VV = 2 * T.side
  hstep : T.step = 1 ∨ T.step = T.L
  sl_lt : ∀ x < T.n, T.sl x < 8
  ps_lt : ∀ x < T.n, T.ps x < T.P
  q_sl_ps : ∀ x < T.n, T.q (T.sl x) (T.ps x) = x
  q_lt : ∀ a < 8, ∀ p < T.P, T.q a p < T.n
  sl_q : ∀ a < 8, ∀ p < T.P, T.sl (T.q a p) = a
  ps_q : ∀ a < 8, ∀ p < T.P, T.ps (T.q a p) = p
  u_lt : ∀ a < 8, ∀ p < T.P, T.u a p < T.side
  v_ge : ∀ a < 8, ∀ p < T.P, T.side ≤ T.v a p
  v_lt : ∀ a < 8, ∀ p < T.P, T.v a p < T.VV
  inc_u : ∀ a < 8, ∀ p < T.P, ∃ i < 8, T.incAt a (T.u a p) i = p
  inc_v : ∀ a < 8, ∀ p < T.P, ∃ i < 8, T.incAt a (T.v a p) i = p
  simple : ∀ a < 8, ∀ p < T.P, ∀ p' < T.P, T.u a p = T.u a p' → T.v a p = T.v a p' → p = p'
  dist0 : ∀ a < 8, ∀ s < T.VV, T.dist a s s = 0
  distL : ∀ a < 8, ∀ s < T.VV, ∀ p < T.P,
    T.dist a s (T.u a p) ≤ T.dist a s (T.v a p) + 1 ∧
      T.dist a s (T.v a p) ≤ T.dist a s (T.u a p) + 1

theorem Facts.q_inj {T : Tabs} (F : Facts T) {a p a' p' : ℕ} (ha : a < 8) (hp : p < T.P)
    (ha' : a' < 8) (hp' : p' < T.P) (h : T.q a p = T.q a' p') : a = a' ∧ p = p' := by
  constructor
  · rw [← F.sl_q a ha p hp, h, F.sl_q a' ha' p' hp']
  · rw [← F.ps_q a ha p hp, h, F.ps_q a' ha' p' hp']

/-! ### The configurations to be excluded -/

/-- Qubit numbers of a support given in slice coordinates. -/
def qset (T : Tabs) (S : Finset (ℕ × ℕ)) : Finset ℕ := S.image fun e => T.q e.1 e.2

/-- What a minimum-weight logical of weight `≤ W` looks like in slice coordinates: valid
coordinates, zero syndrome (P) and (G), no proper nonempty zero-syndrome subset, every
stabilizer row met in at most half of it, and not certified as a stabilizer by `isStab`. -/
structure MinSupp (T : Tabs) (W : ℕ) (S : Finset (ℕ × ℕ)) : Prop where
  valid : ∀ e ∈ S, e.1 < 8 ∧ e.2 < T.P
  ne : S.Nonempty
  pos : PosEven S
  hu : FibEven (vtx T.u) S
  hv : FibEven (vtx T.v) S
  card : S.card ≤ W
  minimal : ∀ X, X ⊆ S → X.Nonempty → PosEven X → FibEven (vtx T.u) X → FibEven (vtx T.v) X →
    X = S
  half : ∀ i, 2 * (T.stabRow i).countP (fun x => decide (x ∈ qset T S)) ≤ (T.stabRow i).length
  notStab : ∀ qs : List ℕ, (∀ x, x ∈ qs ↔ x ∈ qset T S) → T.isStab qs = false

/-- Two occupied slices, anchored least position. -/
def BadA (T : Tabs) (W : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  MinSupp T W S ∧ ∃ a b p₀, a < b ∧ b < 8 ∧ (∀ e ∈ S, e.1 = a ∨ e.1 = b) ∧
    (∃ a', (a', p₀) ∈ S) ∧ (∀ e ∈ S, p₀ ≤ e.2) ∧ p₀ % T.L < T.step

/-- A decomposition into circuits of the slice graphs with an anchored shortest circuit of
length `≤ W / 3`. -/
def BadB (T : Tabs) (W : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  MinSupp T W S ∧ ∃ (D : Finset (Finset (ℕ × ℕ))) (C₀ : Finset (ℕ × ℕ)) (a₀ p₀ : ℕ),
    (D : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id ∧ D.biUnion id = S ∧
    (∀ X ∈ D, IsSliceCircuit T.u T.v X ∧ (∃ a, ∀ e ∈ X, e.1 = a) ∧ 4 ≤ X.card ∧ Even X.card) ∧
    C₀ ∈ D ∧ (∀ X ∈ D, C₀.card ≤ X.card) ∧ C₀.card ≤ W / 3 ∧
    (a₀, p₀) ∈ C₀ ∧ (∀ e ∈ C₀, p₀ ≤ e.2) ∧ p₀ % T.L < T.step

/-- Every anchored position below `P` is the position of a root. -/
theorem exists_root {T : Tabs} (F : Facts T) {p : ℕ} (hp : p < T.P) (h : p % T.L < T.step) :
    ∃ r < 64 * T.step, rootPos T r = p := by
  have hL := F.Lpos
  have hdm := Nat.div_add_mod p T.L
  have hdiv : p / T.L < 64 := by
    rw [Nat.div_lt_iff_lt_mul hL, ← F.hP]; exact hp
  have hs : 0 < T.step := by omega
  refine ⟨p / T.L * T.step + p % T.L, ?_, ?_⟩
  · have : p / T.L * T.step ≤ 63 * T.step := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold rootPos
    have h1 : (p / T.L * T.step + p % T.L) / T.step = p / T.L := by
      rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt h, Nat.add_zero]
    have h2 : (p / T.L * T.step + p % T.L) % T.step = p % T.L := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    rw [h1, h2, Nat.mul_comm]
    exact hdm

end QEDVerify.Check01
