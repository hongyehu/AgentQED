/-
Code-specific rules of the "slice" searches for code8 and code9
(rule catalogue: `verification/rules/BY_CODE.md`, rule IDs C8-R1 … C8-R19 and
C9-R1 … C9-R18, Lean targets L1 … L19). The tags `8S` and `9S` refer to `slices.cpp` in
`memory/entries/0010_code8/tools/` and `memory/entries/0011_code9/tools/`, respectively.
`FH` denotes `filters.hpp` and `8P` denotes code8's `prepare.py`.

Everything in this file is proved: no `sorry`, no axioms beyond Lean's three standard
ones (see the `#print axioms` block at the end).  The statements are abstract; each
docstring names the rules it covers and says how its hypotheses correspond to the program.

Sections
   1  event merge (C8-R18)                      9  root jobs (C8-R8)
   2  additivity and budget tests (C8-R17)     10  affine solution sets (C8-R12, C8-R6 (b))
   3  bounds inside one cell (C8-R13–R15,      11  the local listing (C8-R10)
      C9-R13)                                  12  `cover` is exact (C8-R15)
   4  slices and cells (C8-R1, R5, R6, C9-R14) 13  final row-space test (C8-R19)
   5  translation (C8-R2, C8-R7)               14  the slice-order skeleton of the search
   6  hashed pair-correlation floor (C8-R16)       (section 3.3 of the catalogue)
   7  transport by a permutation (C8-R2, R3)   15  from M-bit masks to Z_M (C8-R16)
   8  packed majority test (C8-R4)

What is NOT here, and cannot be read off from this file:
* any statement about the C++ itself: that the tables are built as specified, that the
  Gaussian elimination in `Linear::build` returns a kernel basis, that `PCLMUL` and the
  shifts compute what sections 6 and 15 call `conv` and `refl`, masks, memo tables,
  threads;
* the instantiation of the skeleton theorem of section 14 for the concrete codes: its
  hypotheses (`hroot`, `hgate`, `hfloor`) are the local rules of sections 3–11 applied to
  the target word, and that link is by the reviewer's reading, not by Lean;
* the hypotheses on the input ((H1)–(H6) of the catalogue): they are hypotheses here.
See `verification/rules/RULES.md`.
-/
import QEDVerify

namespace QEDVerify.Code08

open Finset

/-! ## 1. Event merge (C8-R18, C9-R17)

Setting.  `ι` is the set of unfixed slices, ordered by slice id.  `l i` is the floor
`lo[i]`, `p i` the priority `priority[s.fixed][i]` (an integer, negative in the program),
`R = W - spent` the remaining budget, `w i` the weight that a completion puts on slice `i`.
An *event* `(i, k)`, `k ≥ l i`, reads "slice `i` receives weight `k`"; its key is
`(k + p i, i)`, compared lexicographically.
-/

section EventMerge

variable {ι : Type*} [LinearOrder ι]

/-- Key of the event "slice `i` receives weight `k`": `(k + p i, i)` in the lexicographic
order (first the integer, then the slice id). -/
def key (p : ι → ℤ) (i : ι) (k : ℤ) : ℤ ×ₗ ι := toLex (k + p i, i)

theorem key_le_iff {p : ι → ℤ} {i j : ι} {k m : ℤ} :
    key p i k ≤ key p j m ↔ k + p i < m + p j ∨ (k + p i = m + p j ∧ i ≤ j) := by
  unfold key
  rw [Prod.Lex.toLex_le_toLex]

theorem key_lt_iff {p : ι → ℤ} {i j : ι} {k m : ℤ} :
    key p i k < key p j m ↔ k + p i < m + p j ∨ (k + p i = m + p j ∧ i < j) := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]

theorem key_lt_key_self {p : ι → ℤ} (i : ι) {k m : ℤ} (h : k < m) : key p i k < key p i m :=
  key_lt_iff.2 (Or.inl (by omega))

theorem key_le_key_self {p : ι → ℤ} (i : ι) {k m : ℤ} (h : k ≤ m) : key p i k ≤ key p i m := by
  rcases eq_or_lt_of_le h with h' | h'
  · rw [h']
  · exact le_of_lt (key_lt_key_self i h')

/-- Events of different slices have different keys. -/
theorem key_ne_of_ne {p : ι → ℤ} {i j : ι} (h : i ≠ j) (k m : ℤ) : key p i k ≠ key p j m := by
  intro heq
  have h1 : key p i k ≤ key p j m := le_of_eq heq
  have h2 : key p j m ≤ key p i k := le_of_eq heq.symm
  rcases key_le_iff.1 h1 with a | ⟨a, a'⟩ <;> rcases key_le_iff.1 h2 with b | ⟨b, b'⟩
  · omega
  · omega
  · omega
  · exact h (le_antisymm a' b')

/-- For a weight profile `w` there is a slice whose event `(v, w v)` has the least key. -/
theorem exists_least_event [Fintype ι] [Nonempty ι] (p w : ι → ℤ) :
    ∃ v, ∀ i, key p v (w v) ≤ key p i (w i) := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => key p i (w i)) Finset.univ_nonempty
  exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩

/-- … and it is unique: every weight profile belongs to exactly one branch. -/
theorem least_event_unique {p w : ι → ℤ} {v v' : ι}
    (hv : ∀ i, key p v (w v) ≤ key p i (w i)) (hv' : ∀ i, key p v' (w v') ≤ key p i (w i)) :
    v = v' := by
  by_contra hne
  exact key_ne_of_ne hne _ _ (le_antisymm (hv v') (hv' v))

/-- **Event merge, part (b): propagation.**  If the event `(v, w v)` has the least key
among the events `(i, w i)` of a weight profile, every other slice `u` satisfies
`w u ≥ w v + p v - p u + [u < v]`.  This is the floor that `accept` writes into
`a.lo[u]` (`8S:181–183`, `9S:143–145`: `score - priority[s.fixed][u] + int(u<v)`). -/
theorem floor_of_least {p w : ι → ℤ} {v : ι} (hv : ∀ i, key p v (w v) ≤ key p i (w i))
    (u : ι) (hu : u ≠ v) : w v + p v - p u + (if u < v then 1 else 0) ≤ w u := by
  rcases key_le_iff.1 (hv u) with h1 | ⟨h1, h2⟩
  · split_ifs <;> omega
  · have h3 : ¬ u < v := fun h => hu (le_antisymm (le_of_lt h) h2)
    rw [ite_eq_right h3]
    omega

/-! ### The abstract statement: the least event of a completion is among the first
`R - Σ l + 1` events -/

/-- `D` is an initial segment ("down-set") of the events `(i, k)`, `k ≥ l i`, in the order
of their keys. -/
def IsInitial (p l : ι → ℤ) (D : Finset (ι × ℤ)) : Prop :=
  (∀ e ∈ D, l e.1 ≤ e.2) ∧
    ∀ e ∈ D, ∀ i k, l i ≤ k → key p i k ≤ key p e.1 e.2 → (i, k) ∈ D

/-- "The set of the `K` least events" is well defined: two initial segments of the same
size are equal. -/
theorem IsInitial.eq_of_card_eq {p l : ι → ℤ} {D D' : Finset (ι × ℤ)}
    (hD : IsInitial p l D) (hD' : IsInitial p l D') (h : D.card = D'.card) : D = D' := by
  have hsubs : D ⊆ D' ∨ D' ⊆ D := by
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    obtain ⟨e, he, he'⟩ := Finset.not_subset.1 h1
    obtain ⟨f, hf', hf⟩ := Finset.not_subset.1 h2
    rcases le_total (key p e.1 e.2) (key p f.1 f.2) with hle | hle
    · exact he' (hD'.2 f hf' e.1 e.2 (hD.1 e he) hle)
    · exact hf (hD.2 e he f.1 f.2 (hD'.1 f hf') hle)
  rcases hsubs with hsub | hsub
  · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm)
  · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq h)).symm

/-- **Event merge, part (a), abstract form.**  Let `D` be an initial segment of the events
with at least `R - Σ l + 1` elements (for instance "the first `R - Σ l + 1` events of the
merged order").  For every weight profile `w` with `l ≤ w` and `Σ w ≤ R`, the event
`(v, w v)` of LEAST key among the profile's events lies in `D`.

This is the step the reviewer had to supply.  The agent's `proof.md` only says that SOME
event `(i, w i)` lies in `D`; the pruning in `accept` needs it for the least one. -/
theorem least_event_mem_initial [Fintype ι] {p l w : ι → ℤ} {R : ℤ} {D : Finset (ι × ℤ)}
    (hD : IsInitial p l D) (hK : R - ∑ i, l i + 1 ≤ D.card)
    (hlw : ∀ i, l i ≤ w i) (hR : ∑ i, w i ≤ R)
    {v : ι} (hv : ∀ i, key p v (w v) ≤ key p i (w i)) : (v, w v) ∈ D := by
  by_contra hcon
  -- no event of the profile is in `D`, hence all of `D` lies strictly below the profile
  have hlt : ∀ e ∈ D, e.2 < w e.1 := by
    intro e he
    by_contra hge
    have hge' : w e.1 ≤ e.2 := not_lt.1 hge
    have h1 : (e.1, w e.1) ∈ D :=
      hD.2 e he e.1 (w e.1) (hlw e.1) (key_le_key_self e.1 hge')
    exact hcon (hD.2 (e.1, w e.1) h1 v (w v) (hlw v) (hv e.1))
  -- count `D` slice by slice
  have hfib : ∀ i, ((D.filter fun e => e.1 = i).card : ℤ) ≤ w i - l i := by
    intro i
    have h1 : (D.filter fun e => e.1 = i).card ≤ (Finset.Ico (l i) (w i)).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro e he
        have he' := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        refine Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨?_, ?_⟩)
        · rw [← he'.2]; exact hD.1 e he'.1
        · rw [← he'.2]; exact hlt e he'.1
      · intro e he e' he' hsnd
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
        have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2
        exact Prod.ext (h2.trans h3.symm) hsnd
    rw [Int.card_Ico] at h1
    have h4 : ((w i - l i).toNat : ℤ) = w i - l i :=
      Int.toNat_of_nonneg (by have := hlw i; omega)
    have h5 : ((D.filter fun e => e.1 = i).card : ℤ) ≤ ((w i - l i).toNat : ℤ) := by
      exact_mod_cast h1
    omega
  have hcard : (D.card : ℤ) = ∑ i, ((D.filter fun e => e.1 = i).card : ℤ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := D)
      (t := (Finset.univ : Finset ι)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    exact_mod_cast h
  have hsum : (D.card : ℤ) ≤ ∑ i, (w i - l i) := by
    rw [hcard]
    exact Finset.sum_le_sum fun i _ => hfib i
  rw [Finset.sum_sub_distrib] at hsum
  omega

/-! ### The procedure `choices` (`8S:263–285`, `9S:225–247`) -/

/-- The slice that one iteration of the loop `8S:278–281` increments: the index whose NEXT
event `(i, caps i + 1)` has the least key.  `nextSlice_iff` shows this is exactly
`*min_element(vs, caps[a]+priority[a] < caps[b]+priority[b])`, the first minimiser of
`caps + priority` in slice-id order. -/
noncomputable def nextSlice [Fintype ι] [Nonempty ι] (p c : ι → ℤ) : ι :=
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => key p i (c i + 1)) Finset.univ_nonempty)

theorem nextSlice_le [Fintype ι] [Nonempty ι] (p c : ι → ℤ) (i : ι) :
    key p (nextSlice p c) (c (nextSlice p c) + 1) ≤ key p i (c i + 1) :=
  (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset ι)
    (fun i => key p i (c i + 1)) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

theorem nextSlice_unique [Fintype ι] [Nonempty ι] {p c : ι → ℤ} {m : ι}
    (hm : ∀ i, key p m (c m + 1) ≤ key p i (c i + 1)) : m = nextSlice p c := by
  by_contra hne
  exact key_ne_of_ne hne _ _ (le_antisymm (hm _) (nextSlice_le p c m))

/-- `nextSlice` in the program's terms: `m` minimises `caps + priority`, and every slice
with a smaller id has a strictly larger value (`std::min_element` returns the first
minimum of a list that is in increasing id order). -/
theorem nextSlice_iff [Fintype ι] [Nonempty ι] {p c : ι → ℤ} {m : ι} :
    m = nextSlice p c ↔
      (∀ i, c m + p m ≤ c i + p i) ∧ ∀ i, i < m → c m + p m < c i + p i := by
  constructor
  · intro hm
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have h := nextSlice_le p c i
      rw [← hm] at h
      rcases key_le_iff.1 h with h | ⟨h, _⟩ <;> omega
    · have h := nextSlice_le p c i
      rw [← hm] at h
      rcases key_le_iff.1 h with h | ⟨_, h'⟩
      · omega
      · exact absurd hi (not_lt.2 h')
  · rintro ⟨h1, h2⟩
    apply nextSlice_unique
    intro i
    rw [key_le_iff]
    by_cases h : c m + 1 + p m < c i + 1 + p i
    · exact Or.inl h
    · refine Or.inr ⟨by have := h1 i; omega, ?_⟩
      by_contra hmi
      have := h2 i (not_le.1 hmi)
      omega

/-- One iteration of the loop `8S:278–281`: `caps[v]++` for `v = nextSlice`. -/
noncomputable def step [Fintype ι] [Nonempty ι] (p c : ι → ℤ) : ι → ℤ :=
  fun i => if i = nextSlice p c then c i + 1 else c i

/-- `caps` after `n` iterations, starting from `caps[v] = lo[v] - 1` (`8S:275–277`). -/
noncomputable def capsAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) : ℕ → ι → ℤ
  | 0 => fun i => l i - 1
  | n + 1 => step p (capsAfter p l n)

/-- The caps that `choices` returns: `rem - base + 1` iterations, `rem = R`,
`base = Σ lo`.  (`choices` returns the pairs `(v, caps v)` with `caps v ≥ lo v`; for a
single unfixed slice this is `(v, rem)`, the special case at `8S:271`.) -/
noncomputable def caps [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (R : ℤ) : ι → ℤ :=
  capsAfter p l (R - ∑ i, l i + 1).toNat

theorem le_step [Fintype ι] [Nonempty ι] (p c : ι → ℤ) (i : ι) : c i ≤ step p c i := by
  unfold step
  split_ifs <;> omega

theorem le_capsAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (n : ℕ) (i : ι) :
    l i - 1 ≤ capsAfter p l n i := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact le_trans ih (le_step p _ i)

theorem sum_step [Fintype ι] [Nonempty ι] (p c : ι → ℤ) :
    ∑ i, (step p c i + 1) = ∑ i, (c i + 1) + 1 := by
  have h : ∀ i, step p c i + 1 = (c i + 1) + (if i = nextSlice p c then 1 else 0) := by
    intro i
    unfold step
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  simp

/-- After `n` iterations exactly `n` events have been taken: `Σ (caps i - l i + 1) = n`. -/
theorem sum_capsAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (n : ℕ) :
    ∑ i, (capsAfter p l n i + 1) = ∑ i, l i + n := by
  induction n with
  | zero => simp [capsAfter]
  | succ n ih =>
    show ∑ i, (step p (capsAfter p l n) i + 1) = ∑ i, l i + ((n + 1 : ℕ) : ℤ)
    rw [sum_step, ih]
    push_cast
    ring

theorem step_initial [Fintype ι] [Nonempty ι] (p l c : ι → ℤ)
    (h : ∀ j i, l j ≤ c j → key p j (c j) < key p i (c i + 1))
    (j i : ι) (hj : l j ≤ step p c j) : key p j (step p c j) < key p i (step p c i + 1) := by
  have hi : key p i (c i + 1) ≤ key p i (step p c i + 1) :=
    key_le_key_self i (by have := le_step p c i; omega)
  by_cases hjm : j = nextSlice p c
  · have hjs : step p c j = c j + 1 := by
      unfold step
      rw [ite_eq_left hjm]
    rw [hjs]
    by_cases hij : i = j
    · rw [hij, hjs]
      exact key_lt_key_self _ (by omega)
    · have hle : key p j (c j + 1) ≤ key p i (c i + 1) := by
        have := nextSlice_le p c i
        rw [← hjm] at this
        exact this
      exact lt_of_lt_of_le (lt_of_le_of_ne hle (key_ne_of_ne (Ne.symm hij) _ _)) hi
  · have hjs : step p c j = c j := by
      unfold step
      rw [ite_eq_right hjm]
    rw [hjs] at hj ⊢
    exact lt_of_lt_of_le (h j i hj) hi

/-- The events taken after `n` iterations form an initial segment: every taken event
`(j, k)`, `k ≤ caps j`, has a smaller key than every event not yet taken. -/
theorem capsAfter_initial [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (n : ℕ) :
    ∀ j i, l j ≤ capsAfter p l n j →
      key p j (capsAfter p l n j) < key p i (capsAfter p l n i + 1) := by
  induction n with
  | zero =>
    intro j i hj
    have h0 : capsAfter p l 0 j = l j - 1 := rfl
    omega
  | succ n ih =>
    intro j i hj
    exact step_initial p l (capsAfter p l n) ih j i hj

/-- The set of events that the caps `c` offer: `(i, k)` with `l i ≤ k ≤ c i`. -/
def eventsUpTo [Fintype ι] (l c : ι → ℤ) : Finset (ι × ℤ) :=
  Finset.univ.biUnion fun i => (Finset.Icc (l i) (c i)).image fun k => (i, k)

theorem mem_eventsUpTo [Fintype ι] {l c : ι → ℤ} {i : ι} {k : ℤ} :
    (i, k) ∈ eventsUpTo l c ↔ l i ≤ k ∧ k ≤ c i := by
  simp only [eventsUpTo, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨a, k', h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨i, k, h, rfl, rfl⟩

theorem card_eventsUpTo [Fintype ι] (l c : ι → ℤ) :
    (eventsUpTo l c).card = ∑ i, (c i + 1 - l i).toNat := by
  unfold eventsUpTo
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (fun k k' h => (Prod.mk.inj h).2), Int.card_Icc]
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro e he he'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨k', _, h⟩ := Finset.mem_image.1 he'
    exact hij (Prod.mk.inj h).1.symm

/-- **The greedy loop computes the first `n` events.**  After `n` iterations of `choices`,
the offered events `(i, k)`, `l i ≤ k ≤ caps i`, are an initial segment of the merged
order with exactly `n` elements (by `IsInitial.eq_of_card_eq` it is THE set of the `n`
least events). -/
theorem isInitial_capsAfter [Fintype ι] [Nonempty ι] (p l : ι → ℤ) (n : ℕ) :
    IsInitial p l (eventsUpTo l (capsAfter p l n)) ∧
      (eventsUpTo l (capsAfter p l n)).card = n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, k⟩ he
    exact (mem_eventsUpTo.1 he).1
  · rintro ⟨j, m⟩ he i k hik hkey
    obtain ⟨hjm, hmc⟩ := mem_eventsUpTo.1 he
    refine mem_eventsUpTo.2 ⟨hik, ?_⟩
    by_contra hcon
    have h1 : capsAfter p l n i + 1 ≤ k := by omega
    have h2 := capsAfter_initial p l n j i (le_trans hjm hmc)
    have h3 : key p i (capsAfter p l n i + 1) ≤ key p j (capsAfter p l n j) :=
      le_trans (key_le_key_self i h1) (le_trans hkey (key_le_key_self j hmc))
    exact absurd (lt_of_lt_of_le h2 h3) (lt_irrefl _)
  · have h1 : ((eventsUpTo l (capsAfter p l n)).card : ℤ)
        = ∑ i, (capsAfter p l n i + 1 - l i) := by
      rw [card_eventsUpTo, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact Int.toNat_of_nonneg (by have := le_capsAfter p l n i; omega)
    rw [Finset.sum_sub_distrib, sum_capsAfter] at h1
    omega

/-- **Event merge, part (a), as `choices` computes it.**  If a completion puts weight
`w i ≥ l i` on every unfixed slice and `Σ w ≤ R`, and `v` is the slice whose event
`(v, w v)` has the least key, then `w v ≤ caps v`: slice `v` is offered by `choices` with
a cap that admits the completion's word. -/
theorem least_event_le_caps [Fintype ι] [Nonempty ι] (p l w : ι → ℤ) (R : ℤ)
    (hlw : ∀ i, l i ≤ w i) (hR : ∑ i, w i ≤ R)
    (v : ι) (hv : ∀ i, key p v (w v) ≤ key p i (w i)) : w v ≤ caps p l R v := by
  have hsum_l : ∑ i, l i ≤ ∑ i, w i := Finset.sum_le_sum fun i _ => hlw i
  have hnat : ((R - ∑ i, l i + 1).toNat : ℤ) = R - ∑ i, l i + 1 :=
    Int.toNat_of_nonneg (by omega)
  obtain ⟨hinit, hcard⟩ := isInitial_capsAfter p l (R - ∑ i, l i + 1).toNat
  have hmem := least_event_mem_initial hinit (by rw [hcard, hnat]) hlw hR hv
  exact (mem_eventsUpTo.1 hmem).2

/-- **Event merge (C8-R18, C9-R17), as the search uses it.**  Fix a state; `ι` = unfixed
slices, `l` = floors, `p` = priorities of this state, `R = W - spent`.  Let `w` be the
slice weights of ANY completion (`l ≤ w`, `Σ w ≤ R`; no minimality, no symmetry), and `v`
the slice whose event `(v, w v)` has the least key.  Then
* `Σ l ≤ R`, so `choices` does not return the empty list (`8S:270`);
* `l v ≤ caps v` and `w v ≤ caps v`: `choices` offers `v` (`8S:283`) and the listing for
  `v`, which enumerates all words of weight `≤ caps v`, reaches the completion's word;
* for every other unfixed slice `u`, the floor that `accept` writes,
  `max (lo u) (w v + p v - p u + [u < v])` (`8S:181–183`), is still `≤ w u`.
By `least_event_unique` the slice `v` is unique, so every weight profile is followed in
exactly one branch. -/
theorem event_merge [Fintype ι] [Nonempty ι] (p l w : ι → ℤ) (R : ℤ)
    (hlw : ∀ i, l i ≤ w i) (hR : ∑ i, w i ≤ R)
    (v : ι) (hv : ∀ i, key p v (w v) ≤ key p i (w i)) :
    ∑ i, l i ≤ R ∧ l v ≤ caps p l R v ∧ w v ≤ caps p l R v ∧
      ∀ u, u ≠ v → max (l u) (w v + p v - p u + if u < v then 1 else 0) ≤ w u := by
  have h1 := least_event_le_caps p l w R hlw hR v hv
  refine ⟨le_trans (Finset.sum_le_sum fun i _ => hlw i) hR, le_trans (hlw v) h1, h1, ?_⟩
  intro u hu
  exact max_le (hlw u) (floor_of_least hv u hu)

/-- With a single unfixed slice the caps reduce to the special case `8S:271`:
`choices` returns `(v, rem)`. -/
theorem caps_eq_of_subsingleton [Fintype ι] [Nonempty ι] [Subsingleton ι] (p l : ι → ℤ)
    (R : ℤ) (v : ι) (h : l v ≤ R) : caps p l R v = R := by
  have h1 := sum_capsAfter p l (R - ∑ i, l i + 1).toNat
  unfold caps
  simp only [Fintype.sum_subsingleton _ v] at h1 ⊢
  omega

/-- The same with the program's types: floors `lo`, slice weights `x` and the budget are
natural numbers, priorities are integers.  `spent + Σ x ≤ W` is "the completion has weight
at most `W`" (see `budget_remaining`).  Conclusions, in program order: the test at `8S:270`
passes; slice `v` is offered with a cap `≥ x v`; the tests of `accept` at `8S:172` pass;
the propagated floors stay valid. -/
theorem event_merge_nat [Fintype ι] [Nonempty ι] (prio : ι → ℤ) (lo x : ι → ℕ) (W spent : ℕ)
    (hlo : ∀ i, lo i ≤ x i) (hW : spent + ∑ i, x i ≤ W)
    (v : ι) (hv : ∀ i, key prio v (x v) ≤ key prio i (x i)) :
    spent + ∑ i, lo i ≤ W ∧
      ((lo v : ℤ) ≤ caps prio (fun i => (lo i : ℤ)) ((W : ℤ) - spent) v) ∧
      ((x v : ℤ) ≤ caps prio (fun i => (lo i : ℤ)) ((W : ℤ) - spent) v) ∧
      (lo v ≤ x v ∧ x v + spent ≤ W) ∧
      ∀ u, u ≠ v →
        max (lo u : ℤ) ((x v : ℤ) + prio v - prio u + if u < v then 1 else 0) ≤ (x u : ℤ) := by
  have hR : ∑ i, ((x i : ℕ) : ℤ) ≤ (W : ℤ) - spent := by
    have h : ((spent + ∑ i, x i : ℕ) : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
    rw [Nat.cast_add, Nat.cast_sum] at h
    omega
  obtain ⟨h1, h2, h3, h4⟩ := event_merge prio (fun i => (lo i : ℤ)) (fun i => (x i : ℤ))
    ((W : ℤ) - spent) (fun i => by exact_mod_cast hlo i) hR v hv
  have hxv : x v ≤ ∑ i, x i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (x i)) (Finset.mem_univ v)
  refine ⟨?_, h2, h3, ⟨hlo v, by omega⟩, h4⟩
  have h5 : ((∑ i, lo i : ℕ) : ℤ) ≤ (W : ℤ) - spent := by
    rw [Nat.cast_sum]
    exact h1
  omega

/-- Rounding a floor up to the common parity (code9, `9S:153`, `9S:364`:
`lo += (lo ^ parity) & 1`) keeps it valid for a weight of that parity. -/
theorem round_floor_to_parity {lo w ρ : ℕ} (h : lo ≤ w) (hw : w % 2 = ρ) :
    lo + (if lo % 2 = ρ then 0 else 1) ≤ w := by
  split_ifs with h1 <;> omega

end EventMerge

/-! ## 2. Additivity over disjoint slices and the budget tests (C8-R17, C9-R16) -/

section Additivity

variable {Q : Type*} [Fintype Q] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of `x` inside slice `v`, for a map `sl` sending each qubit to its slice. -/
def sliceWt (sl : Q → ι) (x : Q → ZMod 2) (v : ι) : ℕ :=
  ((supp x).filter fun q => sl q = v).card

/-- **Additivity (C8-R17, L17).**  The slices partition the qubits, so the weight of a word
is the sum of its slice weights. -/
theorem wt_eq_sum_sliceWt (sl : Q → ι) (x : Q → ZMod 2) : wt x = ∑ v, sliceWt sl x v := by
  unfold wt sliceWt
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))

/-- Floors add: if `lo v ≤ n v` on the unfixed slices, then
`Σ_fixed n + Σ_unfixed lo ≤ Σ n`. -/
theorem floors_add (n lo : ι → ℕ) (fixed : Finset ι) (hlo : ∀ v, v ∉ fixed → lo v ≤ n v) :
    ∑ v ∈ fixed, n v + ∑ v ∈ fixedᶜ, lo v ≤ ∑ v, n v := by
  rw [← Finset.sum_add_sum_compl fixed n]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum fun v hv => hlo v (Finset.mem_compl.1 hv)) _

/-- **Budget stop rule (C8-R17; `8S:191–192` `need>W`, `8S:270` `base>rem`).**  If the
word `x` has weight `≤ W`, agrees with the fixed slices (so `spent = Σ_fixed sliceWt`) and
respects the floors on the unfixed ones, then `spent + Σ_unfixed lo ≤ W`.  A state with
`spent + Σ lo > W` therefore has no completion of weight `≤ W`.  All comparisons are
"reject only if the bound exceeds `W`", so weight exactly `W` is kept. -/
theorem budget_stop {sl : Q → ι} {x : Q → ZMod 2} {W : ℕ} (hW : wt x ≤ W)
    (fixed : Finset ι) (lo : ι → ℕ) (hlo : ∀ v, v ∉ fixed → lo v ≤ sliceWt sl x v) :
    ∑ v ∈ fixed, sliceWt sl x v + ∑ v ∈ fixedᶜ, lo v ≤ W := by
  have h := floors_add (sliceWt sl x) lo fixed hlo
  rw [← wt_eq_sum_sliceWt] at h
  exact le_trans h hW

/-- The remaining budget: the unfixed slices of a word of weight `≤ W` carry at most
`W - spent`.  This is the hypothesis `spent + Σ x ≤ W` of `event_merge_nat` (there the
sum runs over the subtype of unfixed slices). -/
theorem budget_remaining {sl : Q → ι} {x : Q → ZMod 2} {W : ℕ} (hW : wt x ≤ W)
    (fixed : Finset ι) :
    ∑ v ∈ fixed, sliceWt sl x v + ∑ v ∈ fixedᶜ, sliceWt sl x v ≤ W := by
  rw [Finset.sum_add_sum_compl, ← wt_eq_sum_sliceWt]
  exact hW

/-- **Weight window of one slice (C8-R17; `8S:172`).**  For an unfixed slice `v` the word's
weight on `v` is at least `lo v`, and together with `spent` and the floors of the OTHER
unfixed slices it stays within `W`; in particular `sliceWt v + spent ≤ W`. -/
theorem slice_weight_window {sl : Q → ι} {x : Q → ZMod 2} {W : ℕ} (hW : wt x ≤ W)
    (fixed : Finset ι) (lo : ι → ℕ) (hlo : ∀ v, v ∉ fixed → lo v ≤ sliceWt sl x v)
    (v : ι) (hv : v ∉ fixed) :
    lo v ≤ sliceWt sl x v ∧
      sliceWt sl x v + ∑ u ∈ fixed, sliceWt sl x u + ∑ u ∈ fixedᶜ.erase v, lo u ≤ W := by
  refine ⟨hlo v hv, ?_⟩
  have h1 := budget_remaining (sl := sl) hW fixed
  have h2 : sliceWt sl x v + ∑ u ∈ fixedᶜ.erase v, sliceWt sl x u
      = ∑ u ∈ fixedᶜ, sliceWt sl x u :=
    Finset.add_sum_erase _ _ (Finset.mem_compl.2 hv)
  have h3 : ∑ u ∈ fixedᶜ.erase v, lo u ≤ ∑ u ∈ fixedᶜ.erase v, sliceWt sl x u :=
    Finset.sum_le_sum fun u hu =>
      hlo u (Finset.mem_compl.1 (Finset.mem_of_mem_erase hu))
  omega

end Additivity

/-! ## 3. Lower bounds inside one cell (C8-R13, C8-R14, C8-R15, C9-R13)

One cell `e` of one slice.  `V` is the set of rows of the cell (the positions `Z_M`), `C`
the set of columns (local qubits of the slice) and `ends c ⊆ V` the rows of the cell that
contain column `c` (`col[c].b[e]` as a set).  In code8 every `ends c` has one element
("monomial") or two ("binomial", an edge of the cell graph); in code9 exactly one
(asserted at `8S:331`, `9S:293`).  `T` is a set of columns; a set `t` of rows is *covered*
by `T` if every row of `t` lies in some column of `T`.  The odd rows of `T` (its syndrome
in the cell) are covered by `T` (`covers_supp_syn`), and this is all the bounds use.
-/

section Cell

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- Every row of `t` lies in some column of `T`. -/
def Covers (ends : C → Finset V) (T : Finset C) (t : Finset V) : Prop :=
  ∀ x ∈ t, ∃ c ∈ T, x ∈ ends c

omit [DecidableEq V] [DecidableEq C] in
theorem Covers.mono {ends : C → Finset V} {T : Finset C} {t t' : Finset V}
    (h : Covers ends T t) (ht : t' ⊆ t) : Covers ends T t' :=
  fun x hx => h x (ht hx)

/-- If `T` covers `t` and every column of `T` contains at most two rows of `t`, there is a
set `P ⊆ T` of columns, each containing exactly two rows of `t`, pairwise disjoint inside
`t`, with `|t| ≤ |T| + |P|`.  (Choose for every row of `t` a column through it; `P` are the
columns chosen twice.) -/
theorem exists_pairs_of_covers (ends : C → Finset V) :
    ∀ (T : Finset C) (t : Finset V), (∀ c ∈ T, (ends c ∩ t).card ≤ 2) → Covers ends T t →
      ∃ P : Finset C, P ⊆ T ∧ (∀ c ∈ P, (ends c ∩ t).card = 2) ∧
        (∀ c ∈ P, ∀ c' ∈ P, c ≠ c' → Disjoint (ends c ∩ t) (ends c' ∩ t)) ∧
        t.card ≤ T.card + P.card := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro t _ hcov
    have ht : t = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨c, hc, _⟩ := hcov x hx
      exact absurd hc (Finset.notMem_empty c)
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro c hc
      exact absurd hc (Finset.notMem_empty c)
    · intro c hc
      exact absurd hc (Finset.notMem_empty c)
    · rw [ht]
      exact Nat.zero_le _
  | insert c T' hc ih =>
    intro t h2 hcov
    have h2' : ∀ c' ∈ T', (ends c' ∩ (t \ ends c)).card ≤ 2 := by
      intro c' hc'
      exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
        (h2 c' (Finset.mem_insert_of_mem hc'))
    have hcov' : Covers ends T' (t \ ends c) := by
      intro x hx
      obtain ⟨hxt, hxc⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨c', hc', hxc'⟩ := hcov x hxt
      rcases Finset.mem_insert.1 hc' with h | h
      · rw [h] at hxc'
        exact absurd hxc' hxc
      · exact ⟨c', h, hxc'⟩
    obtain ⟨P', hP'T, hP'2, hP'd, hcard⟩ := ih (t \ ends c) h2' hcov'
    have hsplit : t.card = (t \ ends c).card + (ends c ∩ t).card := by
      have h3 := Finset.card_sdiff_add_card_inter t (ends c)
      have h4 : t ∩ ends c = ends c ∩ t := Finset.inter_comm _ _
      rw [h4] at h3
      omega
    have heq : ∀ c' ∈ P', ends c' ∩ (t \ ends c) = ends c' ∩ t := by
      intro c' hc'
      apply Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_left Finset.sdiff_subset)
      rw [hP'2 c' hc']
      exact h2 c' (Finset.mem_insert_of_mem (hP'T hc'))
    have hdis : ∀ c' ∈ P', Disjoint (ends c ∩ t) (ends c' ∩ t) := by
      intro c' hc'
      rw [← heq c' hc']
      refine Finset.disjoint_left.2 ?_
      intro x hx hx'
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx').2).2 (Finset.mem_inter.1 hx).1
    have hcP : c ∉ P' := fun h => hc (hP'T h)
    by_cases hc2 : (ends c ∩ t).card = 2
    · refine ⟨insert c P', Finset.insert_subset_insert c hP'T, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with h | h
        · rw [h]
          exact hc2
        · rw [← heq a h]
          exact hP'2 a h
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with h | h <;> rcases Finset.mem_insert.1 hb with h' | h'
        · exact absurd (h.trans h'.symm) hab
        · rw [h]
          exact hdis b h'
        · rw [h']
          exact (hdis a h).symm
        · rw [← heq a h, ← heq b h']
          exact hP'd a h b h' hab
      · rw [Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hcP]
        omega
    · refine ⟨P', hP'T.trans (Finset.subset_insert c T'), ?_, ?_, ?_⟩
      · intro a ha
        rw [← heq a ha]
        exact hP'2 a ha
      · intro a ha b hb hab
        rw [← heq a ha, ← heq b hb]
        exact hP'd a ha b hb hab
      · have h5 := h2 c (Finset.mem_insert_self c T')
        rw [Finset.card_insert_of_notMem hc]
        omega

/-- A matching of the graph `adj` inside `t`: a set of pairwise disjoint edges `{x, y}`
with both ends in `t`. -/
def IsMatching (adj : V → V → Prop) (t : Finset V) (Mt : Finset (Finset V)) : Prop :=
  (∀ e ∈ Mt, ∃ x y, x ≠ y ∧ x ∈ t ∧ y ∈ t ∧ adj x y ∧ e = {x, y}) ∧
    ∀ e ∈ Mt, ∀ e' ∈ Mt, e ≠ e' → Disjoint e e'

/-- The doubly used columns form a matching of `G[t]`. -/
theorem exists_matching_of_covers (ends : C → Finset V) (adj : V → V → Prop)
    {T : Finset C} {t : Finset V} (h2 : ∀ c ∈ T, (ends c ∩ t).card ≤ 2)
    (hadj : ∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ∈ t → y ∈ t → x ≠ y → adj x y)
    (hcov : Covers ends T t) :
    ∃ Mt, IsMatching adj t Mt ∧ t.card ≤ T.card + Mt.card := by
  obtain ⟨P, hPT, hP2, hPd, hcard⟩ := exists_pairs_of_covers ends T t h2 hcov
  have hinj : Set.InjOn (fun c => ends c ∩ t) (P : Set C) := by
    intro c hc c' hc' heq
    by_contra hne
    have hd := hPd c (Finset.mem_coe.1 hc) c' (Finset.mem_coe.1 hc') hne
    have hpos : 0 < (ends c ∩ t).card := by
      rw [hP2 c (Finset.mem_coe.1 hc)]
      exact Nat.succ_pos 1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    have heq' : ends c ∩ t = ends c' ∩ t := heq
    have hx' : x ∈ ends c' ∩ t := by
      rw [← heq']
      exact hx
    exact Finset.disjoint_left.1 hd hx hx'
  refine ⟨P.image (fun c => ends c ∩ t), ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 he
    have hce' : ends c ∩ t = e := hce
    obtain ⟨x, y, hxy, hxyeq⟩ := Finset.card_eq_two.1 (hP2 c hc)
    have hx : x ∈ ends c ∩ t := by
      rw [hxyeq]
      exact Finset.mem_insert_self x {y}
    have hy : y ∈ ends c ∩ t := by
      rw [hxyeq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    exact ⟨x, y, hxy, (Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hy).2,
      hadj c (hPT hc) x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1
        (Finset.mem_inter.1 hx).2 (Finset.mem_inter.1 hy).2 hxy, hce'.symm.trans hxyeq⟩
  · intro e he e' he' hne
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 he
    obtain ⟨c', hc', hce'⟩ := Finset.mem_image.1 he'
    have h1 : ends c ∩ t = e := hce
    have h2 : ends c' ∩ t = e' := hce'
    rw [← h1, ← h2]
    refine hPd c hc c' hc' ?_
    intro hcc
    apply hne
    rw [← h1, ← h2, hcc]
  · rw [Finset.card_image_of_injOn hinj]
    exact hcard

/-- **Matching bound (C8-R15, L8).**  Let `T` be a set of columns covering the row set `t`
(for instance `t` = the odd rows of `T`), every column of `T` containing at most two rows
of `t`.  Let `adj` be any graph that contains the pairs of rows of `t` joined by a column of
`T` (the program's `adj[e]`, built from ALL binomial columns of the slice at `8S:333`,
is such a graph).  If `ν` bounds the size of every matching of `adj` inside `t`
(in particular the matching number of `G[t]`), then `|T| ≥ |t| - ν`. -/
theorem matching_bound (ends : C → Finset V) (adj : V → V → Prop)
    {T : Finset C} {t : Finset V} (h2 : ∀ c ∈ T, (ends c ∩ t).card ≤ 2)
    (hadj : ∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ∈ t → y ∈ t → x ≠ y → adj x y)
    (hcov : Covers ends T t) {ν : ℕ} (hν : ∀ Mt, IsMatching adj t Mt → Mt.card ≤ ν) :
    t.card ≤ T.card + ν := by
  obtain ⟨Mt, hM, hcard⟩ := exists_matching_of_covers ends adj h2 hadj hcov
  have := hν Mt hM
  omega

/-- **Isolated-odd bound (C8-R14): `2w - i ≥ n`.**  Let `T` cover `t`, every column of `T`
containing at most two rows of `t`, and let `iso ⊆ t` be rows that no column of `T` joins
to another row of `t` (the program counts the rows of `t` with `adj[e][x] & t == 0`, a
subset of these).  Then `|t| + |iso| ≤ 2 |T|`, i.e. `|T| ≥ ⌈(n + i) / 2⌉`
(`8S:157`, `8S:135`: `(n+iso+1)/2`). -/
theorem isolated_odd_bound (ends : C → Finset V) {T : Finset C} {t iso : Finset V}
    (h2 : ∀ c ∈ T, (ends c ∩ t).card ≤ 2) (hcov : Covers ends T t) (hsub : iso ⊆ t)
    (hiso : ∀ x ∈ iso, ∀ c ∈ T, x ∈ ends c → ∀ y ∈ ends c, y ∈ t → y = x) :
    t.card + iso.card ≤ 2 * T.card := by
  obtain ⟨P, hPT, hP2, hPd, hcard⟩ := exists_pairs_of_covers ends T t h2 hcov
  have hU : P.biUnion (fun c => ends c ∩ t) ⊆ t \ iso := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hx
    refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hxc).2, fun hxi => ?_⟩
    have hle : (ends c ∩ t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have h1 := hiso x hxi c (hPT hc) (Finset.mem_inter.1 hxc).1
      rw [h1 a (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 ha).2,
        h1 b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2]
    have := hP2 c hc
    omega
  have hcardU : (P.biUnion (fun c => ends c ∩ t)).card = 2 * P.card := by
    rw [Finset.card_biUnion (fun c hc c' hc' hne =>
      hPd c (Finset.mem_coe.1 hc) c' (Finset.mem_coe.1 hc') hne),
      Finset.sum_congr rfl (fun c hc => hP2 c hc), Finset.sum_const, smul_eq_mul, mul_comm]
  have h3 := Finset.card_le_card hU
  rw [hcardU, Finset.card_sdiff_of_subset hsub] at h3
  have h5 := Finset.card_le_card hsub
  omega

/-- The bound in the program's form. -/
theorem isolated_odd_bound' (ends : C → Finset V) {T : Finset C} {t iso : Finset V}
    (h2 : ∀ c ∈ T, (ends c ∩ t).card ≤ 2) (hcov : Covers ends T t) (hsub : iso ⊆ t)
    (hiso : ∀ x ∈ iso, ∀ c ∈ T, x ∈ ends c → ∀ y ∈ ends c, y ∈ t → y = x) :
    (t.card + iso.card + 1) / 2 ≤ T.card := by
  have := isolated_odd_bound ends h2 hcov hsub hiso
  omega

/-- Removing a column `s` through `v`: the remaining columns cover `t` without `v`, or
`s` contains a second row `y` of `t` and they cover `t` without `v` and `y`. -/
theorem covers_erase (ends : C → Finset V) {T : Finset C} {t : Finset V}
    (hcov : Covers ends T t) {s : C} {v : V} (hvs : v ∈ ends s) (hvt : v ∈ t)
    (h2 : (ends s ∩ t).card ≤ 2) :
    Covers ends (T.erase s) (t.erase v) ∨
      ∃ y ∈ t, y ≠ v ∧ y ∈ ends s ∧ Covers ends (T.erase s) ((t.erase v).erase y) := by
  by_cases h : ∃ y ∈ t, y ≠ v ∧ y ∈ ends s
  · obtain ⟨y, hyt, hyv, hys⟩ := h
    refine Or.inr ⟨y, hyt, hyv, hys, ?_⟩
    intro x hx
    obtain ⟨hxy, hx'⟩ := Finset.mem_erase.1 hx
    obtain ⟨hxv, hxt⟩ := Finset.mem_erase.1 hx'
    obtain ⟨c, hc, hxc⟩ := hcov x hxt
    refine ⟨c, Finset.mem_erase.2 ⟨?_, hc⟩, hxc⟩
    intro hcs
    rw [hcs] at hxc
    have h3 : 2 < (ends s ∩ t).card :=
      Finset.two_lt_card_iff.2 ⟨v, y, x, Finset.mem_inter.2 ⟨hvs, hvt⟩,
        Finset.mem_inter.2 ⟨hys, hyt⟩, Finset.mem_inter.2 ⟨hxc, hxt⟩,
        Ne.symm hyv, Ne.symm hxv, Ne.symm hxy⟩
    omega
  · refine Or.inl ?_
    intro x hx
    obtain ⟨hxv, hxt⟩ := Finset.mem_erase.1 hx
    obtain ⟨c, hc, hxc⟩ := hcov x hxt
    refine ⟨c, Finset.mem_erase.2 ⟨?_, hc⟩, hxc⟩
    intro hcs
    rw [hcs] at hxc
    exact h ⟨x, hxt, hxv, hxc⟩

/-- **The recursion `cover` (`8S:103–120`), as a certificate.**  `CoverCert adj t d` says
that `d` can be derived as a value for the row set `t` by the steps the program takes:
* `empty`: `cover(∅) = 0`;
* `ideal`: the early return of `⌈|t|/2⌉` (`8S:117`, `best == ideal`);
* `branch`: for a row `v ∈ t`, `1 + m` where `m` is at most the value for `t ∖ {v}` and at
  most the value for `t ∖ {v, u}` for every neighbour `u` of `v` in `t` (`8S:114–119`
  with `m` the minimum; with no neighbour this is `8S:111`, `1 + cover(rest)`);
* `pair`: for a row `v ∈ t` with at least one neighbour in `t`, `1 + m` where `m` is at
  most the value for `t ∖ {v, u}` for every neighbour `u` — WITHOUT the value for
  `t ∖ {v}`.  For a row with exactly one neighbour this is the leaf rule `8S:113`
  (`CoverCert.leaf`).
The program picks `v` of minimum degree; the certificate allows any `v`. -/
inductive CoverCert (adj : V → V → Prop) : Finset V → ℕ → Prop
  | empty : CoverCert adj ∅ 0
  | ideal (t : Finset V) : CoverCert adj t ((t.card + 1) / 2)
  | branch (t : Finset V) (v : V) (d₀ : ℕ) (d : V → ℕ) (m : ℕ) (hv : v ∈ t)
      (h₀ : CoverCert adj (t.erase v) d₀)
      (h : ∀ u ∈ t, u ≠ v → adj v u → CoverCert adj ((t.erase v).erase u) (d u))
      (hm₀ : m ≤ d₀) (hm : ∀ u ∈ t, u ≠ v → adj v u → m ≤ d u) : CoverCert adj t (m + 1)
  | pair (t : Finset V) (v : V) (d : V → ℕ) (m : ℕ) (hv : v ∈ t)
      (hex : ∃ u ∈ t, u ≠ v ∧ adj v u)
      (h : ∀ u ∈ t, u ≠ v → adj v u → CoverCert adj ((t.erase v).erase u) (d u))
      (hm : ∀ u ∈ t, u ≠ v → adj v u → m ≤ d u) : CoverCert adj t (m + 1)

/-- A row with no neighbour in `t` costs one column of its own (`8S:111`). -/
theorem CoverCert.single {adj : V → V → Prop} {t : Finset V} {v : V} {d : ℕ} (hv : v ∈ t)
    (hiso : ∀ u ∈ t, u ≠ v → ¬ adj v u) (h : CoverCert adj (t.erase v) d) :
    CoverCert adj t (d + 1) :=
  CoverCert.branch t v d (fun _ => d) d hv h
    (fun u hu hne ha => absurd ha (hiso u hu hne)) (le_refl _)
    (fun u hu hne ha => absurd ha (hiso u hu hne))

/-- **Leaf pairing (`8S:113`).**  If `v ∈ t` has exactly one neighbour `u` in `t`, the
value `1 + cover(t ∖ {v, u})` may be returned without looking at `t ∖ {v}`. -/
theorem CoverCert.leaf {adj : V → V → Prop} {t : Finset V} {v u : V} {d : ℕ} (hv : v ∈ t)
    (hu : u ∈ t) (huv : u ≠ v) (hadj : adj v u)
    (honly : ∀ u' ∈ t, u' ≠ v → adj v u' → u' = u)
    (h : CoverCert adj ((t.erase v).erase u) d) : CoverCert adj t (d + 1) :=
  CoverCert.pair t v (fun _ => d) d hv ⟨u, hu, huv, hadj⟩
    (fun u' hu' hne ha => by rw [honly u' hu' hne ha]; exact h) (fun _ _ _ _ => le_refl _)

/-- **Soundness of `cover`, including the leaf rule (C8-R15, L9 as far as the search
needs it).**  Every value `d` that the recursion can produce for `t` is a valid lower
bound: any set `T` of columns that covers `t`, with at most two rows of `t` per column and
`adj` containing the pairs joined by a column of `T`, has `|T| ≥ d`.

This is proved directly, without matchings.  The leaf rule holds because covering is
monotone: the columns that cover `t ∖ {v}` also cover `t ∖ {v, u}`.  The catalogue's
stronger claim that `cover` returns EXACTLY `|t| - ν(G[t])` is not needed for soundness;
it is proved separately in section 12 (`CoverRun.add_matchingNumber_eq`). -/
theorem CoverCert.le_card {adj : V → V → Prop} (ends : C → Finset V) {t : Finset V} {d : ℕ}
    (hcert : CoverCert adj t d) :
    ∀ T : Finset C, (∀ c ∈ T, (ends c ∩ t).card ≤ 2) →
      (∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ∈ t → y ∈ t → x ≠ y → adj x y) →
      Covers ends T t → d ≤ T.card := by
  induction hcert with
  | empty =>
    intro T _ _ _
    exact Nat.zero_le _
  | ideal t =>
    intro T h2 _ hcov
    obtain ⟨P, hPT, _, _, hcard⟩ := exists_pairs_of_covers ends T t h2 hcov
    have := Finset.card_le_card hPT
    omega
  | branch t v d₀ d m hv h₀ h hm₀ hm ih₀ ih =>
    intro T h2 hadj hcov
    obtain ⟨s, hs, hvs⟩ := hcov v hv
    have hT : (T.erase s).card + 1 = T.card := Finset.card_erase_add_one hs
    have h2' : ∀ t' : Finset V, t' ⊆ t → ∀ c ∈ T.erase s, (ends c ∩ t').card ≤ 2 := by
      intro t' ht' c hc
      exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left ht'))
        (h2 c (Finset.mem_of_mem_erase hc))
    have hadj' : ∀ t' : Finset V, t' ⊆ t → ∀ c ∈ T.erase s, ∀ x ∈ ends c, ∀ y ∈ ends c,
        x ∈ t' → y ∈ t' → x ≠ y → adj x y := by
      intro t' ht' c hc x hx y hy hxt hyt hxy
      exact hadj c (Finset.mem_of_mem_erase hc) x hx y hy (ht' hxt) (ht' hyt) hxy
    rcases covers_erase ends hcov hvs hv (h2 s hs) with hc | ⟨y, hyt, hyv, hys, hc⟩
    · have h5 := ih₀ (T.erase s) (h2' _ (Finset.erase_subset _ _))
        (hadj' _ (Finset.erase_subset _ _)) hc
      omega
    · have hvy : adj v y := hadj s hs v hvs y hys hv hyt (Ne.symm hyv)
      have hsub : (t.erase v).erase y ⊆ t :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have h5 := ih y hyt hyv hvy (T.erase s) (h2' _ hsub) (hadj' _ hsub) hc
      have h6 := hm y hyt hyv hvy
      omega
  | pair t v d m hv hex h hm ih =>
    intro T h2 hadj hcov
    obtain ⟨s, hs, hvs⟩ := hcov v hv
    have hT : (T.erase s).card + 1 = T.card := Finset.card_erase_add_one hs
    have h2' : ∀ t' : Finset V, t' ⊆ t → ∀ c ∈ T.erase s, (ends c ∩ t').card ≤ 2 := by
      intro t' ht' c hc
      exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left ht'))
        (h2 c (Finset.mem_of_mem_erase hc))
    have hadj' : ∀ t' : Finset V, t' ⊆ t → ∀ c ∈ T.erase s, ∀ x ∈ ends c, ∀ y ∈ ends c,
        x ∈ t' → y ∈ t' → x ≠ y → adj x y := by
      intro t' ht' c hc x hx y hy hxt hyt hxy
      exact hadj c (Finset.mem_of_mem_erase hc) x hx y hy (ht' hxt) (ht' hyt) hxy
    rcases covers_erase ends hcov hvs hv (h2 s hs) with hc | ⟨y, hyt, hyv, hys, hc⟩
    · obtain ⟨u, hut, huv, hvu⟩ := hex
      have hsub : (t.erase v).erase u ⊆ t :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have h5 := ih u hut huv hvu (T.erase s) (h2' _ hsub) (hadj' _ hsub)
        (hc.mono (Finset.erase_subset _ _))
      have h6 := hm u hut huv hvu
      omega
    · have hvy : adj v y := hadj s hs v hvs y hys hv hyt (Ne.symm hyv)
      have hsub : (t.erase v).erase y ⊆ t :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have h5 := ih y hyt hyv hvy (T.erase s) (h2' _ hsub) (hadj' _ hsub) hc
      have h6 := hm y hyt hyv hvy
      omega

end Cell

/-! ### The syndrome of a set of columns in one cell -/

section Syndrome

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The syndrome `σ(T)[e]` of a set `T` of columns in one cell: the sum over `GF(2)` of
the row sets of the columns.  Its support is the set of odd rows. -/
def syn (ends : C → Finset V) (T : Finset C) : V → ZMod 2 := ∑ c ∈ T, indicator (ends c)

omit [Fintype V] [DecidableEq C] in
theorem syn_apply (ends : C → Finset V) (T : Finset C) (x : V) :
    syn ends T x = ∑ c ∈ T, indicator (ends c) x := by
  unfold syn
  rw [Finset.sum_apply]

omit [DecidableEq C] in
/-- An odd row lies in some column of `T`. -/
theorem exists_of_mem_supp_syn {ends : C → Finset V} {T : Finset C} {x : V}
    (hx : x ∈ supp (syn ends T)) : ∃ c ∈ T, x ∈ ends c := by
  by_contra hcon
  have h0 : syn ends T x = 0 := by
    rw [syn_apply]
    apply Finset.sum_eq_zero
    intro c hc
    have hxc : x ∉ ends c := fun h => hcon ⟨c, hc, h⟩
    unfold indicator
    rw [ite_eq_right hxc]
  exact (mem_supp.1 hx) h0

omit [DecidableEq C] in
/-- `T` covers its odd rows. -/
theorem covers_supp_syn (ends : C → Finset V) (T : Finset C) :
    Covers ends T (supp (syn ends T)) :=
  fun _ hx => exists_of_mem_supp_syn hx

theorem sum_indicator (s : Finset V) : ∑ x, indicator s x = (s.card : ZMod 2) := by
  have h : (Finset.univ.filter fun x => x ∈ s) = s := by
    ext x
    simp
  unfold indicator
  rw [Finset.sum_boole, h]

omit [DecidableEq C] in
/-- The weight of the syndrome and the total number of bits of the columns have the same
parity. -/
theorem wt_syn_cast (ends : C → Finset V) (T : Finset C) :
    (wt (syn ends T) : ZMod 2) = ∑ c ∈ T, ((ends c).card : ZMod 2) := by
  rw [← sum_eq_wt, Finset.sum_congr rfl (fun x _ => syn_apply ends T x), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun c _ => sum_indicator (ends c))

omit [DecidableEq C] in
/-- **Unit columns: parity (L12; first half of C9-R14).**  If every column of `T` has an
odd number of bits in the cell (code9: exactly one, asserted at `9S:293`), the syndrome
weight has the parity of `|T|`. -/
theorem wt_syn_mod_two_of_odd {ends : C → Finset V} {T : Finset C}
    (h : ∀ c ∈ T, Odd (ends c).card) : wt (syn ends T) % 2 = T.card % 2 := by
  have h1 := wt_syn_cast ends T
  rw [Finset.sum_congr rfl (fun c hc => ZMod.natCast_eq_one_iff_odd.2 (h c hc)),
    Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).1 h1

omit [DecidableEq C] in
/-- **Binomial parity (C8-R13 (b)).**  If every column of `T` has an even number of bits in
the cell (code8: no monomial column, `mono[e]` false), the syndrome has even weight; an
odd target is infeasible (`return 999` at `8S:130`, `8S:155`). -/
theorem even_wt_syn_of_even {ends : C → Finset V} {T : Finset C}
    (h : ∀ c ∈ T, Even (ends c).card) : Even (wt (syn ends T)) := by
  have h1 := wt_syn_cast ends T
  rw [Finset.sum_eq_zero (fun c hc => ZMod.natCast_eq_zero_iff_even.2 (h c hc))] at h1
  exact ZMod.natCast_eq_zero_iff_even.1 h1

omit [DecidableEq C] in
/-- The syndrome weight is at most the total number of bits of the columns. -/
theorem wt_syn_le_sum (ends : C → Finset V) (T : Finset C) :
    wt (syn ends T) ≤ ∑ c ∈ T, (ends c).card := by
  have hsub : supp (syn ends T) ⊆ T.biUnion ends := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := exists_of_mem_supp_syn hx
    exact Finset.mem_biUnion.2 ⟨c, hc, hxc⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

omit [DecidableEq C] in
/-- **Popcount bound (C9-R13; `9S:103`, `9S:117–121`).**  If every column of `T` has at
most one bit in the cell, then `|T| ≥ popcount(σ(T)[e])`. -/
theorem wt_syn_le_card {ends : C → Finset V} {T : Finset C}
    (h : ∀ c ∈ T, (ends c).card ≤ 1) : wt (syn ends T) ≤ T.card := by
  have h1 := wt_syn_le_sum ends T
  have h2 : ∑ c ∈ T, (ends c).card ≤ ∑ _c ∈ T, 1 := Finset.sum_le_sum h
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
  omega

omit [Fintype V] [DecidableEq C] in
/-- **Zero-target floor 2 (C8-R13 (a), C9-R13; `8S:122–125`, `9S:103`).**  If every column
of `T` has a nonzero component in the cell, a NONEMPTY `T` with zero syndrome in that
cell has at least two columns.  (Used only for slices that must be nonempty.) -/
theorem two_le_card_of_syn_eq_zero {ends : C → Finset V} {T : Finset C} (hT : T.Nonempty)
    (hne : ∀ c ∈ T, (ends c).Nonempty) (h0 : syn ends T = 0) : 2 ≤ T.card := by
  by_contra hcon
  have hpos : 0 < T.card := Finset.card_pos.2 hT
  have h1 : T.card = 1 := by omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have hcT : c ∈ T := by
    rw [hc]
    exact Finset.mem_singleton_self c
  obtain ⟨x, hx⟩ := hne c hcT
  have h2 : syn ends T x = 1 := by
    rw [syn_apply, hc, Finset.sum_singleton]
    unfold indicator
    rw [ite_eq_left hx]
  rw [h0] at h2
  exact zero_ne_one h2

/-- **Matching bound for a syndrome (C8-R15 as stated in the catalogue).**  If every
column of `T` has at most two bits in the cell and `ν` bounds every matching of the cell
graph inside the odd rows of `T`, then `|T| ≥ n - ν`, `n` the number of odd rows. -/
theorem matching_bound_syn (ends : C → Finset V) (adj : V → V → Prop) (T : Finset C)
    (hcol : ∀ c ∈ T, (ends c).card ≤ 2)
    (hadj : ∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ≠ y → adj x y) {ν : ℕ}
    (hν : ∀ Mt, IsMatching adj (supp (syn ends T)) Mt → Mt.card ≤ ν) :
    wt (syn ends T) ≤ T.card + ν :=
  matching_bound ends adj
    (fun c hc => le_trans (Finset.card_le_card Finset.inter_subset_left) (hcol c hc))
    (fun c hc x hx y hy _ _ hxy => hadj c hc x hx y hy hxy) (covers_supp_syn ends T) hν

/-- **Isolated-odd bound for a syndrome (C8-R14 as stated in the catalogue).**  `iso` is
a set of odd rows that no column of `T` joins to another odd row. -/
theorem isolated_odd_bound_syn (ends : C → Finset V) (T : Finset C) (iso : Finset V)
    (hcol : ∀ c ∈ T, (ends c).card ≤ 2) (hsub : iso ⊆ supp (syn ends T))
    (hiso : ∀ x ∈ iso, ∀ c ∈ T, x ∈ ends c → ∀ y ∈ ends c, y ∈ supp (syn ends T) → y = x) :
    (wt (syn ends T) + iso.card + 1) / 2 ≤ T.card :=
  isolated_odd_bound' ends
    (fun c hc => le_trans (Finset.card_le_card Finset.inter_subset_left) (hcol c hc))
    (covers_supp_syn ends T) hsub hiso

/-- **`cover` is a valid floor for a syndrome (C8-R15, the value the program uses).** -/
theorem CoverCert.le_card_syn {adj : V → V → Prop} (ends : C → Finset V) (T : Finset C)
    (hcol : ∀ c ∈ T, (ends c).card ≤ 2)
    (hadj : ∀ c ∈ T, ∀ x ∈ ends c, ∀ y ∈ ends c, x ≠ y → adj x y) {d : ℕ}
    (hcert : CoverCert adj (supp (syn ends T)) d) : d ≤ T.card :=
  hcert.le_card ends T
    (fun c hc => le_trans (Finset.card_le_card Finset.inter_subset_left) (hcol c hc))
    (fun c hc x hx y hy _ _ hxy => hadj c hc x hx y hy hxy) (covers_supp_syn ends T)

end Syndrome

/-! ## 4. Slices and cells (C8-R1, C8-R5, C8-R6, C9-R14) -/

section Slices

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem mem_kerOf {κ : Type*} {H : κ → Finset Q} {x : Q → ZMod 2} :
    x ∈ kerOf H ↔ ∀ i, parityOn (H i) x = 0 := Iff.rfl

/-- The part of a word inside a set of qubits. -/
def restrict (A : Finset Q) (x : Q → ZMod 2) : Q → ZMod 2 :=
  fun q => if q ∈ A then x q else 0

omit [Fintype Q] in
theorem parityOn_split {h A B : Finset Q} (hAB : Disjoint A B) (hh : h ⊆ A ∪ B)
    (x : Q → ZMod 2) :
    parityOn h x = parityOn h (restrict A x) + parityOn h (restrict B x) := by
  unfold parityOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  unfold restrict
  rcases Finset.mem_union.1 (hh hq) with hA | hB
  · have hB : q ∉ B := fun hB => Finset.disjoint_left.1 hAB hA hB
    rw [ite_eq_left hA, ite_eq_right hB, add_zero]
  · have hA : q ∉ A := fun hA => Finset.disjoint_left.1 hAB hA hB
    rw [ite_eq_right hA, ite_eq_left hB, zero_add]

omit [Fintype Q] in
/-- **Cell decomposition of the syndrome (C8-R1, C9-R1).**  Suppose every row `H i` of the
syndrome matrix lies inside two disjoint sets `A i`, `B i` of qubits (hypothesis (H1): the
row belongs to a cell `(r, j)`, `A i` is U-slice `j` and `B i` is V-slice `a + r`;
`prepare.py` and the assert at `8S:314` check this).  Then `x` has zero syndrome iff for
every row the parity of the U part equals the parity of the V part.  For row `t` of cell
`(r, j)` these two parities are bit `t` of `σ_j(x_j)[r]` and of `σ_{a+r}(x_{a+r})[j]`, so
this is the statement "the two sides of every cell agree". -/
theorem mem_kerOf_iff_cells {κ : Type*} (H A B : κ → Finset Q)
    (hAB : ∀ i, Disjoint (A i) (B i)) (hH : ∀ i, H i ⊆ A i ∪ B i) (x : Q → ZMod 2) :
    x ∈ kerOf H ↔
      ∀ i, parityOn (H i) (restrict (A i) x) = parityOn (H i) (restrict (B i) x) := by
  rw [mem_kerOf]
  constructor
  · intro hx i
    have h := hx i
    rw [parityOn_split (hAB i) (hH i)] at h
    exact zmod2_eq_of_add_eq_zero h
  · intro h i
    rw [parityOn_split (hAB i) (hH i), h i]
    exact zmod2_add_self _

variable {ι : Type*} [DecidableEq ι]

/-- The part `x_i` of a word in block (slice) `i`, for a map `blk` from qubits to blocks. -/
def piece (blk : Q → ι) (x : Q → ZMod 2) (i : ι) : Q → ZMod 2 :=
  fun q => if blk q = i then x q else 0

omit [Fintype Q] [DecidableEq Q] in
theorem piece_apply_of_eq {blk : Q → ι} {x : Q → ZMod 2} {i : ι} {q : Q} (h : blk q = i) :
    piece blk x i q = x q := by
  unfold piece
  rw [ite_eq_left h]

omit [Fintype Q] [DecidableEq Q] in
theorem piece_apply_of_ne {blk : Q → ι} {x : Q → ZMod 2} {i : ι} {q : Q} (h : blk q ≠ i) :
    piece blk x i q = 0 := by
  unfold piece
  rw [ite_eq_right h]

theorem supp_piece (blk : Q → ι) (x : Q → ZMod 2) (i : ι) :
    supp (piece blk x i) = (supp x).filter fun q => blk q = i := by
  ext q
  rw [Finset.mem_filter, mem_supp, mem_supp]
  by_cases h : blk q = i
  · rw [piece_apply_of_eq h]
    exact ⟨fun hx => ⟨hx, h⟩, fun hx => hx.1⟩
  · rw [piece_apply_of_ne h]
    exact ⟨fun hx => absurd rfl hx, fun hx => absurd hx.2 h⟩

theorem wt_piece (blk : Q → ι) (x : Q → ZMod 2) (i : ι) :
    wt (piece blk x i) = sliceWt blk x i := by
  unfold wt sliceWt
  rw [supp_piece]

theorem sum_piece (blk : Q → ι) (x : Q → ZMod 2) (i : ι) :
    ∑ q, piece blk x i q = (sliceWt blk x i : ZMod 2) := by
  rw [sum_eq_wt, wt_piece]

omit [Fintype Q] [DecidableEq Q] in
theorem piece_permute (sl : Q → ι) (σ : Equiv.Perm Q) (hσ : ∀ q, sl (σ q) = sl q)
    (x : Q → ZMod 2) (v : ι) : piece sl (permute σ x) v = permute σ (piece sl x v) := by
  funext q
  have h : sl (σ.symm q) = sl q := by
    have h1 := hσ (σ.symm q)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  show (if sl q = v then x (σ.symm q) else 0) = if sl (σ.symm q) = v then x (σ.symm q) else 0
  rw [h]

/-- A permutation that maps every slice to itself preserves all slice weights
(C8-R2 (b): translation preserves every slice weight and the active set). -/
theorem sliceWt_permute (sl : Q → ι) (σ : Equiv.Perm Q) (hσ : ∀ q, sl (σ q) = sl q)
    (x : Q → ZMod 2) (v : ι) : sliceWt sl (permute σ x) v = sliceWt sl x v := by
  rw [← wt_piece, ← wt_piece, piece_permute sl σ hσ, wt_permute]

/-- **Pure-slice lemma (C8-R6 (a), C9-R6, L2).**  Let `K = ker H`, let `blk` assign a
block to every qubit and let `s` be a set of blocks such that every row of `H` meets at
most one block of `s` (for `s` = the U-slices: row `t` of cell `(r, j)` meets only U-slice
`j`; likewise for the V-slices).  If a logical `x` is supported on the blocks of `s` (a
"pure" word), then one of its parts `x_i`, `i ∈ s`, is already a logical, of weight at most
`wt x`.  Hence `pure()`, which tests every nonzero kernel word of every single slice up to
weight `W`, finds a witness whenever a pure logical of weight `≤ W` exists.  No minimality
of `x` is used.  (Built on the shared `Sector.exists_logical_piece`.) -/
theorem exists_logical_block {κ : Type*} {C : Sector Q} (H : κ → Finset Q)
    (hK : C.K = kerOf H) (blk : Q → ι) (s : Finset ι)
    (hrow : ∀ k, ∀ q ∈ H k, ∀ q' ∈ H k, blk q ∈ s → blk q' ∈ s → blk q = blk q')
    {x : Q → ZMod 2} (hx : C.IsLogical x) (hsupp : ∀ q, x q ≠ 0 → blk q ∈ s) :
    ∃ i ∈ s, C.IsLogical (piece blk x i) ∧ wt (piece blk x i) ≤ wt x := by
  have hsum : ∑ i ∈ s, piece blk x i = x := by
    funext q
    rw [Finset.sum_apply]
    by_cases hq : blk q ∈ s
    · rw [Finset.sum_eq_single_of_mem (blk q) hq]
      · exact piece_apply_of_eq rfl
      · intro j _ hj
        exact piece_apply_of_ne (Ne.symm hj)
    · have hx0 : x q = 0 := by
        by_contra h
        exact hq (hsupp q h)
      rw [hx0]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjq : blk q = j
      · rw [piece_apply_of_eq hjq, hx0]
      · exact piece_apply_of_ne hjq
  have hxk : ∀ k, parityOn (H k) x = 0 := by
    have h := hx.1
    rw [hK] at h
    exact mem_kerOf.1 h
  have hker : ∀ i ∈ s, piece blk x i ∈ C.K := by
    intro i hi
    rw [hK, mem_kerOf]
    intro k
    by_cases hex : ∃ q₀ ∈ H k, blk q₀ = i
    · obtain ⟨q₀, hq₀, hb⟩ := hex
      have heq : parityOn (H k) (piece blk x i) = parityOn (H k) x := by
        unfold parityOn
        apply Finset.sum_congr rfl
        intro q' hq'
        by_cases hb' : blk q' = i
        · exact piece_apply_of_eq hb'
        · have hns : blk q' ∉ s := by
            intro hs'
            have hi' : blk q₀ ∈ s := by
              rw [hb]
              exact hi
            exact hb' ((hrow k q' hq' q₀ hq₀ hs' hi').trans hb)
          have hx0 : x q' = 0 := by
            by_contra h
            exact hns (hsupp q' h)
          rw [piece_apply_of_ne hb', hx0]
      rw [heq]
      exact hxk k
    · unfold parityOn
      apply Finset.sum_eq_zero
      intro q' hq'
      exact piece_apply_of_ne (fun h => hex ⟨q', hq', h⟩)
  have hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (supp (piece blk x i)) (supp (piece blk x j)) := by
    intro i _ j _ hij
    rw [supp_piece, supp_piece]
    refine Finset.disjoint_left.2 ?_
    intro q hq hq'
    exact hij ((Finset.mem_filter.1 hq).2.symm.trans (Finset.mem_filter.1 hq').2)
  have hlog : C.IsLogical (∑ i ∈ s, piece blk x i) := by
    rw [hsum]
    exact hx
  obtain ⟨i, hi, hl, hw⟩ := Sector.exists_logical_piece s (piece blk x) hker hdisj hlog
  rw [hsum] at hw
  exact ⟨i, hi, hl, hw⟩

omit [Fintype Q] [DecidableEq Q] [DecidableEq ι] in
/-- **Pure/mixed split (C8-R5, C9-R5).**  A set of active slices lies on the U side, or on
the V side, or meets both.  (That the loop `8S:399` enumerates exactly the subsets meeting
both sides is a statement about bit masks and is not formalized.) -/
theorem pure_or_mixed {α β : Type*} (A : Set (α ⊕ β)) :
    (∀ v ∈ A, ∃ j, v = Sum.inl j) ∨ (∀ v ∈ A, ∃ r, v = Sum.inr r) ∨
      ((∃ j, Sum.inl j ∈ A) ∧ ∃ r, Sum.inr r ∈ A) := by
  by_cases h1 : ∃ j, Sum.inl j ∈ A
  · by_cases h2 : ∃ r, Sum.inr r ∈ A
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · refine Or.inl ?_
      intro v hv
      cases v with
      | inl j => exact ⟨j, rfl⟩
      | inr r => exact absurd ⟨r, hv⟩ h2
  · refine Or.inr (Or.inl ?_)
    intro v hv
    cases v with
    | inl j => exact absurd ⟨j, hv⟩ h1
    | inr r => exact ⟨r, rfl⟩

/-- **Active-set loop of code8 (C8-R5; `8S:399`).**  For `active` in `1 … 127` the test
`(active&15)&&(active&112)` holds exactly when `active` contains a U-slice (bits 0–3) and
a V-slice (bits 4–6).  Checked by evaluation of all 128 cases. -/
theorem code8_mixed_masks : ∀ a < 128, (a &&& 15 ≠ 0 ∧ a &&& 112 ≠ 0) ↔
    ((∃ j < 4, a.testBit j = true) ∧ ∃ r < 7, 4 ≤ r ∧ a.testBit r = true) := by
  decide

/-- **Active-set loop of code9 (C9-R5; `9S:361`).**  The test `(active&31)&&(active&480)`
holds exactly when `active` contains a U-slice (bits 0–4) and a V-slice (bits 5–8).
Checked by evaluation of all 512 cases. -/
theorem code9_mixed_masks : ∀ a < 512, (a &&& 31 ≠ 0 ∧ a &&& 480 ≠ 0) ↔
    ((∃ j < 5, a.testBit j = true) ∧ ∃ r < 9, 5 ≤ r ∧ a.testBit r = true) := by
  decide +kernel

/-! ### Common parity (C9-R14) -/

/-- The sum of the parities of `x` on a family of rows counts every qubit as often as it
occurs in the rows. -/
theorem sum_parityOn_rows {V : Type*} [Fintype V] (row : V → Finset Q) (x : Q → ZMod 2) :
    ∑ t, parityOn (row t) x
      = ∑ q, x q * ((Finset.univ.filter fun t => q ∈ row t).card : ZMod 2) := by
  have h1 : ∀ t, parityOn (row t) x = ∑ q, if q ∈ row t then x q else 0 := by
    intro t
    unfold parityOn
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : q ∈ row t
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- One cell equates the parities of its two slices: if every qubit of U-slice `j` and of
V-slice `r` lies in an odd number of rows of the cell and every other qubit in an even
number (code9: exactly one row, resp. none), then a word with zero syndrome on the cell
has `|x_j| ≡ |x_r| (mod 2)`. -/
theorem slice_parity_pair {α β V : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    (slice : Q → α ⊕ β) (row : V → Finset Q) (j : α) (r : β)
    (hunit : ∀ q, ((Finset.univ.filter fun t => q ∈ row t).card : ZMod 2) =
      if slice q = Sum.inl j ∨ slice q = Sum.inr r then 1 else 0)
    (x : Q → ZMod 2) (hx : ∀ t, parityOn (row t) x = 0) :
    sliceWt slice x (Sum.inl j) % 2 = sliceWt slice x (Sum.inr r) % 2 := by
  have h1 : ∑ t, parityOn (row t) x = 0 := Finset.sum_eq_zero (fun t _ => hx t)
  rw [sum_parityOn_rows] at h1
  have h2 : ∀ q, x q * ((Finset.univ.filter fun t => q ∈ row t).card : ZMod 2)
      = piece slice x (Sum.inl j) q + piece slice x (Sum.inr r) q := by
    intro q
    rw [hunit q]
    by_cases hA : slice q = Sum.inl j
    · have hB : slice q ≠ Sum.inr r := by
        rw [hA]
        exact Sum.inl_ne_inr
      rw [ite_eq_left (Or.inl hA), mul_one, piece_apply_of_eq hA, piece_apply_of_ne hB,
        add_zero]
    · by_cases hB : slice q = Sum.inr r
      · rw [ite_eq_left (Or.inr hB), mul_one, piece_apply_of_ne hA, piece_apply_of_eq hB,
          zero_add]
      · have hAB : ¬ (slice q = Sum.inl j ∨ slice q = Sum.inr r) := fun h => h.elim hA hB
        rw [ite_eq_right hAB, mul_zero, piece_apply_of_ne hA, piece_apply_of_ne hB, add_zero]
  rw [Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_add_distrib, sum_piece, sum_piece]
    at h1
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).1 (zmod2_eq_of_add_eq_zero h1)

omit [Fintype Q] [DecidableEq Q] [DecidableEq ι] in
/-- Parity propagation on a connected graph (L13): a function that agrees along every edge
is constant on connected components. -/
theorem const_of_eqvGen {X : Type*} (r : ι → ι → Prop) (f : ι → X)
    (h : ∀ u v, r u v → f u = f v) {u v : ι} (huv : Relation.EqvGen r u v) : f u = f v := by
  induction huv with
  | rel a b hab => exact h a b hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

omit [Fintype Q] [DecidableEq Q] [DecidableEq ι] in
/-- The slice incidence graph is complete bipartite `K_{a,b}` with `a, b ≥ 1`: if every
U-slice has the parity of every V-slice, all slices have one parity. -/
theorem parity_const_bipartite {α β : Type*} [Nonempty α] [Nonempty β] (n : α ⊕ β → ℕ)
    (h : ∀ j r, n (Sum.inl j) % 2 = n (Sum.inr r) % 2) : ∃ ρ, ρ < 2 ∧ ∀ v, n v % 2 = ρ := by
  obtain ⟨j₀⟩ := ‹Nonempty α›
  obtain ⟨r₀⟩ := ‹Nonempty β›
  refine ⟨n (Sum.inl j₀) % 2, Nat.mod_lt _ (by omega), ?_⟩
  intro v
  cases v with
  | inl j => rw [h j r₀, h j₀ r₀]
  | inr r => rw [h j₀ r]

/-- **Common-parity rule (C9-R14).**  Slices are indexed by `α ⊕ β` (U-slices and
V-slices, both families nonempty), `cell j r t` is row `t` of the cell shared by U-slice
`j` and V-slice `r`.  Hypothesis `hunit` packs (H1) and (H2) for code9: a qubit of U-slice
`j` or V-slice `r` lies in exactly one row of that cell (asserted at `9S:293`), any other
qubit in none; only the parity of the count is used.  Then for every word `x` with zero
syndrome all slice weights `|x_v|` — including the zeros of inactive slices — have one
common parity `ρ`. -/
theorem common_parity {α β V : Type*} [Fintype V] [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] (slice : Q → α ⊕ β) (cell : α → β → V → Finset Q)
    (hunit : ∀ j r q, ((Finset.univ.filter fun t => q ∈ cell j r t).card : ZMod 2) =
      if slice q = Sum.inl j ∨ slice q = Sum.inr r then 1 else 0)
    (x : Q → ZMod 2) (hx : ∀ j r t, parityOn (cell j r t) x = 0) :
    ∃ ρ, ρ < 2 ∧ ∀ v, sliceWt slice x v % 2 = ρ :=
  parity_const_bipartite (sliceWt slice x)
    (fun j r => slice_parity_pair slice (cell j r) j r (hunit j r) x (hx j r))

omit [Fintype Q] [DecidableEq Q] [DecidableEq ι] in
/-- Consequences of a common parity `ρ` of the slice weights `n` (C9-R14): for `ρ = 1`
every slice is active (the program runs `ρ = 1` only with the full active set, `9S:361`);
for `ρ = 0` every active slice has weight `≥ 2` (root floor `max(parity ? 1 : 2, …)`,
`9S:364`). -/
theorem parity_consequences (n : ι → ℕ) {ρ : ℕ} (hρ : ∀ v, n v % 2 = ρ) :
    (ρ = 1 → ∀ v, 1 ≤ n v) ∧ (ρ = 0 → ∀ v, n v ≠ 0 → 2 ≤ n v) := by
  refine ⟨fun h v => ?_, fun h v hv => ?_⟩
  · have := hρ v
    omega
  · have := hρ v
    omega

omit [Fintype Q] [DecidableEq Q] in
/-- With a common parity, a word with two different active slices has weight `≥ 4`,
PROVIDED there are at least four slices (needed in the odd case, where all slices are
active; code9 has nine).  This justifies the guard `W >= 4` of the mixed search
(`9S:352`, `9S:361`). -/
theorem mixed_weight_ge_four [Fintype ι] (n : ι → ℕ) {ρ : ℕ} (hρ : ∀ v, n v % 2 = ρ)
    (hcard : 4 ≤ Fintype.card ι) {u v : ι} (huv : u ≠ v) (hu : n u ≠ 0) (hv : n v ≠ 0) :
    4 ≤ ∑ w, n w := by
  by_cases h0 : ρ = 0
  · have h1 := hρ u
    have h2 := hρ v
    have h3 : ∑ w ∈ ({u, v} : Finset ι), n w ≤ ∑ w, n w :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair huv] at h3
    omega
  · have h1 : ∀ w, 1 ≤ n w := by
      intro w
      have h2 := hρ w
      have h3 := hρ u
      omega
    have h4 : ∑ _w : ι, 1 ≤ ∑ w, n w := Finset.sum_le_sum (fun w _ => h1 w)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h4
    omega

end Slices

/-! ## 5. Translation (C8-R2, C8-R7, C9-R7)

Qubits are pairs `(f, t)`: a fibre `f : Φ` and a position `t : G`.  For the codes `G` is
the cyclic group `Z_M`; nothing below uses more than a commutative group.  The translation
`τ^k` is `(f, t) ↦ (f, t + k)`.  A local index of the program is `l = M·f' + t`, so "the
least local index of a slice word is `≡ 0 (mod M)`" means: the least fibre that the word
meets contains position `0`.
-/

section Translation

variable {Φ G : Type*} [AddCommGroup G]

/-- `(f, t) ↦ (f, t + k)`. -/
def shift (k : G) (q : Φ × G) : Φ × G := (q.1, q.2 + k)

theorem shift_injective (k : G) : Function.Injective (shift (Φ := Φ) k) := by
  intro a b h
  have h1 : (shift k a).1 = (shift k b).1 := congrArg Prod.fst h
  have h2 : (shift k a).2 = (shift k b).2 := congrArg Prod.snd h
  exact Prod.ext h1 (add_right_cancel h2)

/-- The translation `τ^k` as a permutation of the qubits. -/
def translate (k : G) : Equiv.Perm (Φ × G) where
  toFun q := (q.1, q.2 + k)
  invFun q := (q.1, q.2 - k)
  left_inv q := Prod.ext rfl (add_sub_cancel_right q.2 k)
  right_inv q := Prod.ext rfl (sub_add_cancel q.2 k)

/-- A set of local qubits is in normal position: its least fibre contains position `0`
(least local index `≡ 0 mod M`). -/
def NormalSet [LinearOrder Φ] (P : Finset (Φ × G)) : Prop :=
  ∃ f₀, (f₀, (0 : G)) ∈ P ∧ ∀ q ∈ P, f₀ ≤ q.1

/-- **Translation normalisation (C8-R7, C9-R7, L5).**  Every nonempty set of local qubits
has a translate in normal position. -/
theorem exists_shift_normal [LinearOrder Φ] [DecidableEq G] (P : Finset (Φ × G))
    (hP : P.Nonempty) : ∃ k, NormalSet (P.image (shift k)) := by
  obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image P (fun q => q.1) hP
  refine ⟨-q₀.2, q₀.1, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨q₀, hq₀, ?_⟩
    exact Prod.ext rfl (add_neg_cancel q₀.2)
  · intro q hq
    obtain ⟨q', hq', hqq⟩ := Finset.mem_image.1 hq
    rw [← hqq]
    exact hmin q' hq'

/-- The word `x` is in normal position with respect to slice `s` (the set of fibres `f`
with `sliceOf f = s`): the least fibre of the slice that `x` meets contains position `0`.
This is the condition `q % M == 0` on the least position `q` of the root slice
(`8S:403`, `9S:368`). -/
def NormalAt [LinearOrder Φ] {ι : Type*} (sliceOf : Φ → ι) (s : ι) (x : Φ × G → ZMod 2) :
    Prop :=
  ∃ f₀, sliceOf f₀ = s ∧ x (f₀, 0) ≠ 0 ∧ ∀ q, x q ≠ 0 → sliceOf q.1 = s → f₀ ≤ q.1

/-- **Translation normalisation of a word at a given slice (C8-R7).**  If `x` is nonzero on
slice `s`, some translate of `x` is in normal position at `s`. -/
theorem exists_translate_normalAt [LinearOrder Φ] [Fintype Φ] [Fintype G] {ι : Type*}
    (sliceOf : Φ → ι) (s : ι) (x : Φ × G → ZMod 2)
    (hne : ∃ q, x q ≠ 0 ∧ sliceOf q.1 = s) :
    ∃ k, NormalAt sliceOf s (permute (translate k) x) := by
  classical
  have hne' : (Finset.univ.filter fun q : Φ × G => x q ≠ 0 ∧ sliceOf q.1 = s).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image _ (fun q : Φ × G => q.1) hne'
  obtain ⟨hx₀, hs₀⟩ := (Finset.mem_filter.1 hq₀).2
  refine ⟨-q₀.2, q₀.1, hs₀, ?_, ?_⟩
  · have h : ((q₀.1, (0 : G) - -q₀.2) : Φ × G) = q₀ := Prod.ext rfl (by simp)
    show x (q₀.1, (0 : G) - -q₀.2) ≠ 0
    rw [h]
    exact hx₀
  · intro q hq hqs
    have hq' : x (q.1, q.2 - -q₀.2) ≠ 0 := hq
    exact hmin (q.1, q.2 - -q₀.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq', hqs⟩)

/-- **The two WLOG choices compose (C8-R4 with C8-R7; section 5 of the catalogue).**
Assume every translation is a symmetry of the sector ((H3), (H4); see
`isAut_ofChecks`) and maps the tie-break block `B` (the U qubits) to itself.  Let `root`
assign to every word a slice — in the program, the slice of the κ-least event at the root
state — such that `root` is translation invariant and the root slice of a logical is
active.  If a logical of weight `≤ W` exists, there is ONE logical `x` that
* minimises (weight, weight on `B`) lexicographically, so the majority and tie rules
  (shared `IsMinLogical.two_mul_inter_le`, `IsCostMin.block_tie`, and `packed_majority`
  below) apply to it,
* is in normal position at its own root slice, and
* has weight `≤ W`.
(An instance of the shared `Sector.exists_lexMin_normalized`.) -/
theorem exists_lexMin_translate_normal [LinearOrder Φ] [Fintype Φ] [Fintype G]
    [DecidableEq G] {ι : Type*}
    {C : Sector (Φ × G)} (B : Finset (Φ × G)) (sliceOf : Φ → ι)
    (haut : ∀ k : G, C.IsAut (translate k))
    (hB : ∀ (k : G) (q : Φ × G), translate k q ∈ B ↔ q ∈ B)
    (root : (Φ × G → ZMod 2) → ι)
    (hroot : ∀ (k : G) (x : Φ × G → ZMod 2), root (permute (translate k) x) = root x)
    (hact : ∀ x, C.IsLogical x → ∃ q, x q ≠ 0 ∧ sliceOf q.1 = root x)
    {W : ℕ} (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ x, C.IsCostMin (Sector.lexCost (Sector.blockWt B)) x ∧
      NormalAt sliceOf (root x) x ∧ wt x ≤ W := by
  classical
  refine Sector.exists_lexMin_normalized (Sector.blockWt B)
    (Set.range (translate (Φ := Φ) (G := G))) ?_ ?_
    (fun x => NormalAt sliceOf (root x) x) ?_ h
  · rintro _ ⟨k, rfl⟩
    exact haut k
  · rintro _ ⟨k, rfl⟩ x
    exact blockWt_permute (hB k) x
  · intro v hv
    obtain ⟨k, hk⟩ := exists_translate_normalAt sliceOf (root v) v (hact v hv)
    refine ⟨translate k, ⟨k, rfl⟩, ?_⟩
    show NormalAt sliceOf (root (permute (translate k) v)) (permute (translate k) v)
    rw [hroot k v]
    exact hk

/-- The same with the root slice given as a function `rootOf` of the slice-weight profile
(in the program: the slice of the κ-least event at the root state, which depends only on
the slice weights).  Translation invariance of the root slice is then automatic. -/
theorem exists_lexMin_translate_normal' [LinearOrder Φ] [Fintype Φ] [Fintype G]
    [DecidableEq G] {ι : Type*} [DecidableEq ι] {C : Sector (Φ × G)} (B : Finset (Φ × G))
    (sliceOf : Φ → ι) (haut : ∀ k : G, C.IsAut (translate k))
    (hB : ∀ (k : G) (q : Φ × G), translate k q ∈ B ↔ q ∈ B) (rootOf : (ι → ℕ) → ι)
    (hact : ∀ x, C.IsLogical x →
      sliceWt (fun q : Φ × G => sliceOf q.1) x
        (rootOf (sliceWt (fun q : Φ × G => sliceOf q.1) x)) ≠ 0)
    {W : ℕ} (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ x, C.IsCostMin (Sector.lexCost (Sector.blockWt B)) x ∧
      NormalAt sliceOf (rootOf (sliceWt (fun q : Φ × G => sliceOf q.1) x)) x ∧ wt x ≤ W := by
  refine exists_lexMin_translate_normal B sliceOf haut hB
    (fun x => rootOf (sliceWt (fun q : Φ × G => sliceOf q.1) x)) ?_ ?_ h
  · intro k x
    have h1 : sliceWt (fun q : Φ × G => sliceOf q.1) (permute (translate k) x)
        = sliceWt (fun q : Φ × G => sliceOf q.1) x := by
      funext v
      exact sliceWt_permute _ (translate k) (fun _ => rfl) x v
    show rootOf (sliceWt (fun q : Φ × G => sliceOf q.1) (permute (translate k) x)) = _
    rw [h1]
  · intro x hx
    obtain ⟨q, hq⟩ := Finset.card_ne_zero.1 (hact x hx)
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    exact ⟨q, mem_supp.1 hq1, hq2⟩

end Translation

/-- The translation `τ^k` on local indices `l = M·f + t` of the program. -/
def tauIdx (M k l : ℕ) : ℕ := M * (l / M) + (l % M + k) % M

/-- **Translation normalisation in the program's index arithmetic (C8-R7).**  For a
nonempty set `X` of local indices there is a shift `k < M` after which the least index of
`X` is `≡ 0 (mod M)`: the test `q % M == 0` at `8S:403`. -/
theorem exists_tauIdx_normal (M : ℕ) (hM : 0 < M) (X : Finset ℕ) (hX : X.Nonempty) :
    ∃ k, k < M ∧ ∃ l₀ ∈ X, tauIdx M k l₀ % M = 0 ∧ ∀ l ∈ X, tauIdx M k l₀ ≤ tauIdx M k l := by
  obtain ⟨l₀, hl₀, hmin⟩ : ∃ l₀ ∈ X, ∀ l ∈ X, l₀ ≤ l :=
    ⟨X.min' hX, X.min'_mem hX, fun l hl => X.min'_le l hl⟩
  have hk : (l₀ % M + (M - l₀ % M) % M) % M = 0 := by
    have h1 : l₀ % M < M := Nat.mod_lt _ hM
    by_cases h0 : l₀ % M = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
    · have h3 : (M - l₀ % M) % M = M - l₀ % M := Nat.mod_eq_of_lt (by omega)
      rw [h3, Nat.add_sub_cancel' (le_of_lt h1), Nat.mod_self]
  have h0 : tauIdx M ((M - l₀ % M) % M) l₀ = M * (l₀ / M) := by
    unfold tauIdx
    rw [hk, Nat.add_zero]
  refine ⟨(M - l₀ % M) % M, Nat.mod_lt _ hM, l₀, hl₀, ?_, ?_⟩
  · rw [h0]
    exact Nat.mul_mod_right M (l₀ / M)
  · intro l hl
    rw [h0]
    have h2 : l₀ / M ≤ l / M := Nat.div_le_div_right (hmin l hl)
    exact le_trans (Nat.mul_le_mul_left M h2) (Nat.le_add_right _ _)

/-! ## 6. The hashed pair-correlation floor (C8-R16, C9-R15) -/

section Bucket

variable {Sp B : Type*} [DecidableEq B]

/-- A table that stores, for every bucket `b`, the minimum of `size P` over all enumerated
supports `P ∈ E` whose bucket index `inv P` is `b`, capped at `c + 1` (the value of an
unfilled bucket).  This is `Filter::dist` after `Filter::build` (`FH:32–43`): colliding
supports merge by minimum. -/
def minTable (E : Finset Sp) (size : Sp → ℕ) (inv : Sp → B) (c : ℕ) (b : B) : ℕ :=
  (E.filter fun P => inv P = b).fold min (c + 1) size

/-- `minTable` is exactly the capped minimum over its bucket. -/
theorem le_minTable_iff {E : Finset Sp} {size : Sp → ℕ} {inv : Sp → B} {c : ℕ} {b : B} {n : ℕ} :
    n ≤ minTable E size inv c b ↔ n ≤ c + 1 ∧ ∀ P ∈ E, inv P = b → n ≤ size P := by
  unfold minTable
  rw [Finset.le_fold_min]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun P hP hb => h2 P (Finset.mem_filter.2 ⟨hP, hb⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun P hP => h2 P (Finset.mem_filter.1 hP).1 (Finset.mem_filter.1 hP).2⟩

theorem minTable_le_succ (E : Finset Sp) (size : Sp → ℕ) (inv : Sp → B) (c : ℕ) (b : B) :
    minTable E size inv c b ≤ c + 1 :=
  (Finset.fold_min_le _).2 (Or.inl (le_refl _))

theorem minTable_le_of_mem {E : Finset Sp} {size : Sp → ℕ} {inv : Sp → B} {c : ℕ} {P : Sp}
    (hP : P ∈ E) : minTable E size inv c (inv P) ≤ size P :=
  (Finset.fold_min_le _).2 (Or.inr ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩, le_refl _⟩)

/-- **Hashed floor, abstract form (L10).**  Let `D` be any table that is pointwise at most
`minTable` (so further collisions, or a truncated index, are allowed: they can only lower
entries).  Let `P` be a support such that, if `size P ≤ c`, some enumerated `P' ∈ E` has
the same size and the same bucket index.  Then `D (inv P) ≤ size P`: the table entry read
for `P` is a valid lower bound for its size.  Supports larger than `c` are covered by the
cap `c + 1`. -/
theorem table_le_size {E : Finset Sp} {size : Sp → ℕ} {inv : Sp → B} {c : ℕ} (D : B → ℕ)
    (hD : ∀ b, D b ≤ minTable E size inv c b) (P : Sp)
    (hrep : size P ≤ c → ∃ P' ∈ E, size P' = size P ∧ inv P' = inv P) :
    D (inv P) ≤ size P := by
  refine le_trans (hD _) ?_
  by_cases h : size P ≤ c
  · obtain ⟨P', hP', hs, hi⟩ := hrep h
    rw [← hi, ← hs]
    exact minTable_le_of_mem hP'
  · exact le_trans (minTable_le_succ _ _ _ _ _) (by omega)

/-- The same when the bucket index is `g ∘ φ ∘ y` with `y` equivariant for an action on
the values and `φ` invariant (`g` is any further map, e.g. truncation to 24 bits), and `E`
meets the orbit of every support of size `≤ c`. -/
theorem table_le_size_of_orbit {Γ Y B' : Type*} {E : Finset Sp} {size : Sp → ℕ} {c : ℕ}
    (act : Γ → Y → Y) (y : Sp → Y) (φ : Y → B') (g : B' → B)
    (hφ : ∀ γ a, φ (act γ a) = φ a) (D : B → ℕ)
    (hD : ∀ b, D b ≤ minTable E size (fun P => g (φ (y P))) c b) (P : Sp)
    (hrep : size P ≤ c → ∃ P' ∈ E, size P' = size P ∧ ∃ γ, y P' = act γ (y P)) :
    D (g (φ (y P))) ≤ size P := by
  refine table_le_size (inv := fun P => g (φ (y P))) D hD P ?_
  intro hc
  obtain ⟨P', hP', hs, γ, hγ⟩ := hrep hc
  refine ⟨P', hP', hs, ?_⟩
  show g (φ (y P')) = g (φ (y P))
  rw [hγ, hφ]

/-- Model of `Filter::lower` (`FH:28–31`): for the zero value the separate entry `zero`
(minimum size of an enumerated support with value `0`), otherwise the bucket of the
hashed value `h a`. -/
def filterLower {Y : Type*} [Zero Y] [DecidableEq Y] (E : Finset Sp) (size : Sp → ℕ)
    (y : Sp → Y) (h : Y → B) (c : ℕ) (a : Y) : ℕ :=
  if a = 0 then (E.filter fun P => y P = 0).fold min (c + 1) size
  else minTable E size (fun P => h (y P)) c (h a)

/-- **`Filter::lower` is a valid floor (C8-R16, C9-R15), abstract form.**  The table is
built from the values `y P'` of the enumerated supports.  It is read at a value `a`, and
the support `P` has, if `size P ≤ c`, an enumerated representative `P'` of the same size
whose hash equals the hash of `a` and whose value is zero iff `a` is zero.  Then
`lower(a) ≤ size P`.  With `a = y P` this is the plain use; a different `a` covers a table
shared between two slices whose columns agree up to a common rotation (`8S:345–351`). -/
theorem filterLower_le_size {Y : Type*} [Zero Y] [DecidableEq Y] {E : Finset Sp}
    {size : Sp → ℕ} {y : Sp → Y} {h : Y → B} {c : ℕ} (P : Sp) (a : Y)
    (hrep : size P ≤ c →
      ∃ P' ∈ E, size P' = size P ∧ h (y P') = h a ∧ (y P' = 0 ↔ a = 0)) :
    filterLower E size y h c a ≤ size P := by
  unfold filterLower
  by_cases hc : size P ≤ c
  · obtain ⟨P', hP', hs, hh, h0⟩ := hrep hc
    by_cases hz : a = 0
    · rw [ite_eq_left hz]
      exact (Finset.fold_min_le _).2
        (Or.inr ⟨P', Finset.mem_filter.2 ⟨hP', h0.2 hz⟩, le_of_eq hs⟩)
    · rw [ite_eq_right hz, ← hh, ← hs]
      exact minTable_le_of_mem (inv := fun P => h (y P)) hP'
  · by_cases hz : a = 0
    · rw [ite_eq_left hz]
      exact (Finset.fold_min_le _).2 (Or.inl (by omega))
    · rw [ite_eq_right hz]
      exact le_trans (minTable_le_succ _ _ _ _ _) (by omega)

end Bucket

/-! ### Cyclic correlations are invariant under a common rotation (L11) -/

section Correlation

variable {G : Type*} [AddCommGroup G] {R : Type*}

/-- Rotation by `k` (multiplication by `x^k` in `R[x]/(x^M - 1)`; `rot` at `8S:339`). -/
def rot (k : G) (a : G → R) : G → R := fun i => a (i - k)

/-- Reversal `ã(i) = a(r - i)`.  For `M`-bit masks the program uses `r = M - 1`
(`reflected`, `FH:4–9`); the invariance holds for every `r`. -/
def refl (r : G) (a : G → R) : G → R := fun i => a (r - i)

theorem rot_eq_zero_iff [Zero R] (k : G) (a : G → R) : rot k a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext i
    have h1 := congrFun h (i + k)
    have h2 : rot k a (i + k) = a i := by
      show a (i + k - k) = a i
      rw [add_sub_cancel_right]
    rw [h2] at h1
    exact h1
  · intro h
    rw [h]
    rfl

variable [Fintype G] [CommSemiring R]

/-- Cyclic product (multiplication in `R[x]/(x^M - 1)`; `product`, `FH:10–14`). -/
def conv (a b : G → R) : G → R := fun n => ∑ i, a i * b (n - i)

/-- **Correlation invariance (L11).**  `(x^k a) · (x^k b)~ = a · b̃`: the cyclic
correlation of two masks does not change when both are rotated by the same amount. -/
theorem conv_rot_refl_rot (r k : G) (a b : G → R) :
    conv (rot k a) (refl r (rot k b)) = conv a (refl r b) := by
  funext n
  show ∑ i, a (i - k) * b (r - (n - i) - k) = ∑ i, a i * b (r - (n - i))
  rw [← Equiv.sum_comp (Equiv.subRight k) (fun i => a i * b (r - (n - i)))]
  apply Finset.sum_congr rfl
  intro i _
  have h : r - (n - i) - k = r - (n - (i - k)) := by abel
  rw [h]
  rfl

/-- The bucket index of a pair of masks: any function `mix` of the three correlations
`a·b̃`, `a·ã`, `b·b̃` (`fingerprint`, `FH:15–22`; `mix` includes the 64-bit mixing and the
truncation to 24 bits). -/
def fingerprint {B : Type*} (mix : (G → R) → (G → R) → (G → R) → B) (r : G) (a b : G → R) :
    B :=
  mix (conv a (refl r b)) (conv a (refl r a)) (conv b (refl r b))

/-- **The fingerprint is invariant under a common rotation (C8-R16).** -/
theorem fingerprint_rot {B : Type*} (mix : (G → R) → (G → R) → (G → R) → B) (r k : G)
    (a b : G → R) : fingerprint mix r (rot k a) (rot k b) = fingerprint mix r a b := by
  unfold fingerprint
  rw [conv_rot_refl_rot, conv_rot_refl_rot, conv_rot_refl_rot]

end Correlation

/-! ### Translation acts on cell syndromes by rotation (C8-R2 (a)) -/

section Equivariance

variable {Φ G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq Φ]

omit [Fintype G] in
theorem indicator_image_add (s : Finset G) (k i : G) :
    indicator (s.image (· + k)) i = indicator s (i - k) := by
  have h : i ∈ s.image (· + k) ↔ i - k ∈ s := by
    constructor
    · intro hi
      obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 hi
      have : i - k = a := by
        rw [← hai]
        exact add_sub_cancel_right a k
      rw [this]
      exact ha
    · intro hi
      exact Finset.mem_image.2 ⟨i - k, hi, sub_add_cancel i k⟩
  unfold indicator
  by_cases hi : i - k ∈ s
  · rw [ite_eq_left hi, ite_eq_left (h.2 hi)]
  · rw [ite_eq_right hi, ite_eq_right (fun h' => hi (h.1 h'))]

/-- **(H3) gives equivariant columns (C8-R2 (a)).**  If row `t` of a cell is the
`τ^t`-translate of its row `0` (asserted by `prepare.py`), then translating a qubit by `k`
adds `k` to the set of rows that contain it: its cell syndrome is rotated by `k`. -/
theorem ends_shift_of_rows (row : G → Finset (Φ × G))
    (hrow : ∀ t, row t = (row 0).image (shift t)) (q : Φ × G) (k : G) :
    (Finset.univ.filter fun t => shift k q ∈ row t)
      = (Finset.univ.filter fun t => q ∈ row t).image (· + k) := by
  have hkey : ∀ (q : Φ × G) (t : G), q ∈ row t ↔ (q.1, q.2 - t) ∈ row 0 := by
    intro q t
    rw [hrow t]
    constructor
    · intro h
      obtain ⟨q₀, hq₀, hqq⟩ := Finset.mem_image.1 h
      have h1 : ((q.1, q.2 - t) : Φ × G) = q₀ := by
        rw [← hqq]
        exact Prod.ext rfl (add_sub_cancel_right q₀.2 t)
      rw [h1]
      exact hq₀
    · intro h
      exact Finset.mem_image.2 ⟨(q.1, q.2 - t), h, Prod.ext rfl (sub_add_cancel q.2 t)⟩
  ext t
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨t - k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel t k⟩
    rw [hkey] at h ⊢
    have h1 : ((q.1, q.2 - (t - k)) : Φ × G) = ((shift k q).1, (shift k q).2 - t) := by
      refine Prod.ext rfl ?_
      show q.2 - (t - k) = q.2 + k - t
      abel
    rw [h1]
    exact h
  · rintro ⟨t', ht', rfl⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.1 ht').2
    rw [hkey] at h ⊢
    have h1 : (((shift k q).1, (shift k q).2 - (t' + k)) : Φ × G) = (q.1, q.2 - t') := by
      refine Prod.ext rfl ?_
      show q.2 + k - (t' + k) = q.2 - t'
      abel
    rw [h1]
    exact h

omit [Fintype G] in
/-- If the columns are equivariant, the syndrome of a translated support is the rotated
syndrome. -/
theorem syn_image_shift (ends : Φ × G → Finset G)
    (hends : ∀ q k, ends (shift k q) = (ends q).image (· + k)) (P : Finset (Φ × G)) (k : G) :
    syn ends (P.image (shift k)) = rot k (syn ends P) := by
  funext i
  show syn ends (P.image (shift k)) i = syn ends P (i - k)
  rw [syn_apply, syn_apply, Finset.sum_image (fun a _ b _ h => shift_injective k h)]
  apply Finset.sum_congr rfl
  intro q _
  rw [hends, indicator_image_add]

omit [DecidableEq Φ] in
omit [Fintype G] [DecidableEq Φ] in
/-- Rotating every column footprint by `k` rotates every syndrome by `k`. -/
theorem syn_image_add (ends ends' : Φ × G → Finset G) (k : G)
    (h : ∀ q, ends' q = (ends q).image (· + k)) (P : Finset (Φ × G)) :
    syn ends' P = rot k (syn ends P) := by
  funext i
  show syn ends' P i = syn ends P (i - k)
  rw [syn_apply, syn_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [h, indicator_image_add]

omit [DecidableEq Φ] in
/-- **The pair filter is a valid floor (C8-R16, C9-R15), assembled.**  One slice with
local qubits `Φ × G` (fibres ordered as in the program) and two of its cells.
* `ends₁`, `ends₂` are the column footprints from which the table was built; they are
  translation equivariant ((H3), see `ends_shift_of_rows`).
* `e₁`, `e₂` are the column footprints of the slice that reads the table; they agree with
  `ends₁`, `ends₂` after a common rotation `k₀` (the sharing test `8S:345–351`; `k₀ = 0`,
  `e = ends` for the slice's own table, see `pair_filter_floor`).
* `E` is any finite family of supports containing every nonempty support of size `≤ c`
  in normal position (the program enumerates exactly these with `c = 5`, `FH:32–43`).
* `mix` is an arbitrary function of the three correlations (the hash AND the truncation
  of the index to 24 bits).
Then for EVERY nonempty support `P` of the slice, `Filter::lower` evaluated at the pair of
cell syndromes of `P` is at most `|P|`.  Hash collisions, truncation and the cap `c + 1`
are all covered.

Not covered: that the C++ builds this table, and that `product`/`reflected` compute the
once-folded carry-less product and the bit reversal on 64-bit words.  (Section 15 proves
that these two operations are `conv` and `refl (-1)`, i.e. `r = M - 1`.) -/
theorem pair_filter_floor_shared [LinearOrder Φ] {B : Type*} [DecidableEq B]
    (ends₁ ends₂ : Φ × G → Finset G)
    (h₁ : ∀ q k, ends₁ (shift k q) = (ends₁ q).image (· + k))
    (h₂ : ∀ q k, ends₂ (shift k q) = (ends₂ q).image (· + k))
    (e₁ e₂ : Φ × G → Finset G) (k₀ : G)
    (hs₁ : ∀ q, ends₁ q = (e₁ q).image (· + k₀)) (hs₂ : ∀ q, ends₂ q = (e₂ q).image (· + k₀))
    (r : G) (mix : (G → ZMod 2) → (G → ZMod 2) → (G → ZMod 2) → B) (c : ℕ)
    (E : Finset (Finset (Φ × G)))
    (hE : ∀ P : Finset (Φ × G), P.Nonempty → P.card ≤ c → NormalSet P → P ∈ E)
    (P : Finset (Φ × G)) (hP : P.Nonempty) :
    filterLower E Finset.card (fun P => (syn ends₁ P, syn ends₂ P))
      (fun ab : (G → ZMod 2) × (G → ZMod 2) => fingerprint mix r ab.1 ab.2) c
      (syn e₁ P, syn e₂ P) ≤ P.card := by
  refine filterLower_le_size (y := fun P => (syn ends₁ P, syn ends₂ P)) P
    (syn e₁ P, syn e₂ P) ?_
  intro hc
  obtain ⟨k, hk⟩ := exists_shift_normal P hP
  have hcard : (P.image (shift k)).card = P.card :=
    Finset.card_image_of_injective _ (shift_injective k)
  refine ⟨P.image (shift k), hE _ (hP.image _) (by rw [hcard]; exact hc) hk, hcard, ?_, ?_⟩
  · show fingerprint mix r (syn ends₁ (P.image (shift k))) (syn ends₂ (P.image (shift k)))
      = fingerprint mix r (syn e₁ P) (syn e₂ P)
    rw [syn_image_shift ends₁ h₁, syn_image_shift ends₂ h₂, syn_image_add e₁ ends₁ k₀ hs₁,
      syn_image_add e₂ ends₂ k₀ hs₂, fingerprint_rot, fingerprint_rot]
  · show (syn ends₁ (P.image (shift k)), syn ends₂ (P.image (shift k))) = 0
      ↔ (syn e₁ P, syn e₂ P) = 0
    rw [syn_image_shift ends₁ h₁, syn_image_shift ends₂ h₂, syn_image_add e₁ ends₁ k₀ hs₁,
      syn_image_add e₂ ends₂ k₀ hs₂, Prod.mk_eq_zero, Prod.mk_eq_zero, rot_eq_zero_iff,
      rot_eq_zero_iff, rot_eq_zero_iff, rot_eq_zero_iff]

omit [DecidableEq Φ] in
/-- The pair filter for the slice's own table (`k₀ = 0`). -/
theorem pair_filter_floor [LinearOrder Φ] {B : Type*} [DecidableEq B]
    (ends₁ ends₂ : Φ × G → Finset G)
    (h₁ : ∀ q k, ends₁ (shift k q) = (ends₁ q).image (· + k))
    (h₂ : ∀ q k, ends₂ (shift k q) = (ends₂ q).image (· + k))
    (r : G) (mix : (G → ZMod 2) → (G → ZMod 2) → (G → ZMod 2) → B) (c : ℕ)
    (E : Finset (Finset (Φ × G)))
    (hE : ∀ P : Finset (Φ × G), P.Nonempty → P.card ≤ c → NormalSet P → P ∈ E)
    (P : Finset (Φ × G)) (hP : P.Nonempty) :
    filterLower E Finset.card (fun P => (syn ends₁ P, syn ends₂ P))
      (fun ab : (G → ZMod 2) × (G → ZMod 2) => fingerprint mix r ab.1 ab.2) c
      (syn ends₁ P, syn ends₂ P) ≤ P.card :=
  pair_filter_floor_shared ends₁ ends₂ h₁ h₂ ends₁ ends₂ 0
    (fun q => by simp) (fun q => by simp) r mix c E hE P hP

end Equivariance

/-! ## 7. Transport by a qubit permutation (C8-R2 (b), C8-R3, C9-R3; L1) -/

section Rows

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem parityOn_map_permute (σ : Equiv.Perm Q) (s : Finset Q) (v : Q → ZMod 2) :
    parityOn (s.map σ.toEmbedding) (permute σ v) = parityOn s v := by
  unfold parityOn
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q _
  exact permute_apply σ v q

omit [Fintype Q] in
theorem permute_indicator (σ : Equiv.Perm Q) (s : Finset Q) :
    permute σ (indicator s) = indicator (s.map σ.toEmbedding) := by
  funext q
  have h : q ∈ s.map σ.toEmbedding ↔ σ.symm q ∈ s := Finset.mem_map_equiv
  show (if σ.symm q ∈ s then (1 : ZMod 2) else 0) = if q ∈ s.map σ.toEmbedding then 1 else 0
  by_cases hq : σ.symm q ∈ s
  · rw [ite_eq_left hq, ite_eq_left (h.2 hq)]
  · rw [ite_eq_right hq, ite_eq_right (fun h' => hq (h.1 h'))]

/-- The permutation `σ` maps the set of rows of `H` onto the set of rows of `H'`. -/
def RowsOnto {ι κ : Type*} (σ : Equiv.Perm Q) (H : ι → Finset Q) (H' : κ → Finset Q) : Prop :=
  (∀ i, ∃ j, H' j = (H i).map σ.toEmbedding) ∧ ∀ j, ∃ i, (H i).map σ.toEmbedding = H' j

omit [Fintype Q] in
/-- For a FINITE list of rows it is enough that `σ` maps every row to a row: an injective
self-map of a finite set is onto.  This is the check `all(rot(row) in SS for row in S)`
of `prepare.py` (`8P:69`), which tests one direction only. -/
theorem rowsOnto_of_into {ι : Type*} [Fintype ι] (σ : Equiv.Perm Q) (H : ι → Finset Q)
    (h : ∀ i, ∃ j, H j = (H i).map σ.toEmbedding) : RowsOnto σ H H := by
  classical
  refine ⟨h, ?_⟩
  have hsub : (Finset.univ.image H).image (Finset.map σ.toEmbedding) ⊆ Finset.univ.image H := by
    intro s hs
    obtain ⟨r, hr, hrs⟩ := Finset.mem_image.1 hs
    obtain ⟨i, _, hir⟩ := Finset.mem_image.1 hr
    obtain ⟨j, hj⟩ := h i
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, ?_⟩
    rw [hj, hir, hrs]
  have heq : (Finset.univ.image H).image (Finset.map σ.toEmbedding) = Finset.univ.image H :=
    Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (Finset.card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).symm)
  intro j
  have hj : H j ∈ (Finset.univ.image H).image (Finset.map σ.toEmbedding) := by
    rw [heq]
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
  obtain ⟨r, hr, hrj⟩ := Finset.mem_image.1 hj
  obtain ⟨i, _, hir⟩ := Finset.mem_image.1 hr
  refine ⟨i, ?_⟩
  rw [hir]
  exact hrj

theorem permute_mem_kerOf_iff {ι κ : Type*} {σ : Equiv.Perm Q} {H : ι → Finset Q}
    {H' : κ → Finset Q} (h : RowsOnto σ H H') (v : Q → ZMod 2) :
    permute σ v ∈ kerOf H' ↔ v ∈ kerOf H := by
  rw [mem_kerOf, mem_kerOf]
  constructor
  · intro hv i
    obtain ⟨j, hj⟩ := h.1 i
    rw [← parityOn_map_permute σ, ← hj]
    exact hv j
  · intro hv j
    obtain ⟨i, hi⟩ := h.2 j
    rw [← hi, parityOn_map_permute]
    exact hv i

omit [Fintype Q] in
theorem permute_mem_rowSpace {ι κ : Type*} {σ : Equiv.Perm Q} {H : ι → Finset Q}
    {H' : κ → Finset Q} (h : ∀ i, ∃ j, H' j = (H i).map σ.toEmbedding) {v : Q → ZMod 2}
    (hv : v ∈ rowSpace H) : permute σ v ∈ rowSpace H' := by
  unfold rowSpace at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := h i
    have hx' : x = indicator (H i) := hi.symm
    rw [hx', permute_indicator, ← hj]
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h0 : permute σ (0 : Q → ZMod 2) = 0 := by
      funext q
      rfl
    rw [h0]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : permute σ (x + y) = permute σ x + permute σ y := by
      funext q
      rfl
    rw [h0]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h0 : permute σ (a • x) = a • permute σ x := by
      funext q
      rfl
    rw [h0]
    exact Submodule.smul_mem _ a hx

theorem permute_mem_rowSpace_iff {ι κ : Type*} {σ : Equiv.Perm Q} {H : ι → Finset Q}
    {H' : κ → Finset Q} (h : RowsOnto σ H H') (v : Q → ZMod 2) :
    permute σ v ∈ rowSpace H' ↔ v ∈ rowSpace H := by
  constructor
  · intro hv
    have h' : ∀ j, ∃ i, H i = (H' j).map σ.symm.toEmbedding := by
      intro j
      obtain ⟨i, hi⟩ := h.2 j
      refine ⟨i, ?_⟩
      rw [← hi]
      ext q
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
    have h2 := permute_mem_rowSpace h' hv
    rw [permute_symm_permute] at h2
    exact h2
  · exact permute_mem_rowSpace h.1

/-- **Translation is a symmetry of the sector (C8-R2 (b)).**  If `σ` maps the rows of the
syndrome matrix onto themselves ((H3)) and the rows of the stabilizer matrix onto
themselves ((H4), the flag `shiftok`), then `σ` preserves "zero syndrome" and "stabilizer",
hence maps logicals to logicals (`Sector.IsAut.isLogical_permute`).  Weights are preserved
by `wt_permute`, the U-weight by `blockWt_permute` (shared). -/
theorem isAut_ofChecks {ι κ : Type*} (hx : ι → Finset Q) (hz : κ → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0) (σ : Equiv.Perm Q)
    (h1 : RowsOnto σ hx hx) (h2 : RowsOnto σ hz hz) : (Sector.ofChecks hx hz comm).IsAut σ :=
  ⟨fun v => permute_mem_kerOf_iff h1 v, fun v => permute_mem_rowSpace_iff h2 v⟩

/-- **Transport of an exclusion along a relabelling (L1; C9-R3).**  If `σ` maps the
syndrome rows of one presentation onto those of another and likewise the stabilizer rows,
"no logical of weight `≤ W`" transfers. -/
theorem excluded_transport {ι κ ι' κ' : Type*} (hx : ι → Finset Q) (hz : κ → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0)
    (hx' : ι' → Finset Q) (hz' : κ' → Finset Q)
    (comm' : ∀ i k, parityOn (hx' i) (indicator (hz' k)) = 0) (σ : Equiv.Perm Q)
    (h1 : RowsOnto σ hx hx') (h2 : RowsOnto σ hz hz') {W : ℕ}
    (h : (Sector.ofChecks hx hz comm).Excluded W) : (Sector.ofChecks hx' hz' comm').Excluded W :=
  Sector.Excluded.of_exchange (C := Sector.ofChecks hx hz comm)
    (D := Sector.ofChecks hx' hz' comm') σ
    (fun v => permute_mem_kerOf_iff h1 v) (fun v => permute_mem_rowSpace_iff h2 v) h

/-- **Sector exchange by transposition (C8-R3).**  If a qubit permutation maps the rows
of `hx` onto the rows of `hz` and the rows of `hz` onto the rows of `hx`, an exclusion for
the Z sector (syndrome `hx`, stabilizers `hz`) gives the same exclusion for the X sector
(syndrome `hz`, stabilizers `hx`).  The two set equalities are hypotheses: the decisive
command for code8 does not check them (catalogue, C8-R3). -/
theorem excluded_exchange {ι κ : Type*} (hx : ι → Finset Q) (hz : κ → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0)
    (comm' : ∀ k i, parityOn (hz k) (indicator (hx i)) = 0) (σ : Equiv.Perm Q)
    (h1 : RowsOnto σ hx hz) (h2 : RowsOnto σ hz hx) {W : ℕ}
    (h : (Sector.ofChecks hx hz comm).Excluded W) : (Sector.ofChecks hz hx comm').Excluded W :=
  excluded_transport hx hz comm hz hx comm' σ h1 h2 h

end Rows

/-! ## 8. The packed majority test (C8-R4, C9-R4) -/

section Majority

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

theorem supp_indicator (s : Finset Q) : supp (indicator s) = s := by
  ext q
  rw [mem_supp]
  unfold indicator
  by_cases h : q ∈ s
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

/-- **Packed comparison (L4).**  With `a ≤ a'`, `a_U ≤ a'_U ≤ u ≤ 32`: if `2a' ≤ k` and, in
the tie case `2a' = k`, also `2a'_U ≤ u`, then `2 (32 a + a_U) ≤ 32 k + u`.  (The catalogue
asks for `u ≤ 31`; `u ≤ 32` suffices.) -/
theorem packed_le {a a' aU aU' k u : ℕ} (ha : a ≤ a') (hU : aU ≤ aU') (hUu : aU' ≤ u)
    (hu : u ≤ 32) (h1 : 2 * a' ≤ k) (h2 : 2 * a' = k → 2 * aU' ≤ u) :
    2 * (32 * a + aU) ≤ 32 * k + u := by
  by_cases h : 2 * a' = k
  · have := h2 h
    omega
  · omega

/-- **The stabilizer test of `accept` never rejects the target word (C8-R4, C9-R4).**
Let `x` minimise (weight, weight on `B`) among the logicals (`B` = the U qubits), let `h`
be a supplied stabilizer row with at most 32 qubits in `B` ((H6)), and let `y ⊆ supp x` be
the part of `x` assigned so far.  Then `2 · overlap ≤ threshold` (`8S:196`), where
`overlap = 32 |y ∩ h| + |y ∩ h ∩ B|` (each qubit of an assigned U-slice adds 33, of a
V-slice 32) and `threshold = 32 |h| + |h ∩ B|` (`8S:320`).  The hypothesis (H5)
`hx · hzᵀ = 0` is the field `S_le_K` of `Sector`. -/
theorem packed_majority {C : Sector Q} {B : Finset Q} {x : Q → ZMod 2}
    (hx : C.IsCostMin (Sector.lexCost (Sector.blockWt B)) x) {h : Finset Q}
    (hS : indicator h ∈ C.S) (hU : (h ∩ B).card ≤ 32) {y : Finset Q} (hy : y ⊆ supp x) :
    2 * (32 * (y ∩ h).card + (y ∩ h ∩ B).card) ≤ 32 * h.card + (h ∩ B).card := by
  have hw : wt (indicator h) = h.card := by
    unfold wt
    rw [supp_indicator]
  have hb : Sector.blockWt B (indicator h) = (h ∩ B).card := by
    unfold Sector.blockWt
    rw [supp_indicator]
  have h1 := hx.isMinLogical.two_mul_inter_le hS
  have h2 : 2 * (supp x ∩ supp (indicator h)).card = wt (indicator h) →
      2 * (supp x ∩ supp (indicator h) ∩ B).card ≤ Sector.blockWt B (indicator h) :=
    fun htie => hx.block_tie hS htie
  rw [supp_indicator, hw] at h1
  rw [supp_indicator, hw, hb] at h2
  exact packed_le
    (Finset.card_le_card (Finset.inter_subset_inter_right hy))
    (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.inter_subset_inter_right hy)))
    (Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right))
    hU h1 h2

end Majority

/-! ## 9. Root jobs (C8-R8, C9-R8) -/

section RootJobs

variable {α : Type*} [LinearOrder α]

/-- **Root-job partition, existence (C8-R8, L6).**  A nonempty set `X` of positions is a
singleton `{q}` (job `(q, -1)`), or has a least element `q`, a second-least element
`p > q`, and its remaining elements `T` lie above `p` (job `(q, p)` with `w = {q, p}`,
`ban = {0, …, p}`, `left = cap - 2`); in the second case `|X| = |T| + 2`. -/
theorem root_job_partition (X : Finset α) (hX : X.Nonempty) :
    (∃ q, X = {q}) ∨
      ∃ q p T, q < p ∧ (∀ l ∈ T, p < l) ∧ X = insert q (insert p T) ∧ X.card = T.card + 2 := by
  obtain ⟨q, hq, hqmin⟩ : ∃ q ∈ X, ∀ l ∈ X, q ≤ l :=
    ⟨X.min' hX, X.min'_mem hX, fun l hl => X.min'_le l hl⟩
  by_cases hY : (X.erase q).Nonempty
  · obtain ⟨p, hp, hpmin⟩ : ∃ p ∈ X.erase q, ∀ l ∈ X.erase q, p ≤ l :=
      ⟨(X.erase q).min' hY, (X.erase q).min'_mem hY, fun l hl => (X.erase q).min'_le l hl⟩
    obtain ⟨hpq, hpX⟩ := Finset.mem_erase.1 hp
    refine Or.inr ⟨q, p, (X.erase q).erase p, lt_of_le_of_ne (hqmin p hpX) (Ne.symm hpq), ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨hlp, hl'⟩ := Finset.mem_erase.1 hl
      exact lt_of_le_of_ne (hpmin l hl') (Ne.symm hlp)
    · rw [Finset.insert_erase hp, Finset.insert_erase hq]
    · have h1 := Finset.card_erase_add_one hp
      have h2 := Finset.card_erase_add_one hq
      omega
  · refine Or.inl ⟨q, ?_⟩
    have h1 : X = insert q (X.erase q) := (Finset.insert_erase hq).symm
    rw [Finset.not_nonempty_iff_eq_empty.1 hY] at h1
    rw [h1]
    rfl

/-- **Root-job partition, uniqueness (C8-R8).**  The pair job of a set is determined by the
set: `q`, `p` and the rest `T` can be read off.  Together with `|{q}| = 1 < 2` this says
every nonempty word of the root slice belongs to exactly one job. -/
theorem root_job_unique {q p q' p' : α} {T T' : Finset α} (hqp : q < p)
    (hT : ∀ l ∈ T, p < l) (hqp' : q' < p') (hT' : ∀ l ∈ T', p' < l)
    (h : insert q (insert p T) = insert q' (insert p' T')) : q = q' ∧ p = p' ∧ T = T' := by
  have hmem : ∀ {a b : α} {S : Finset α} {l : α}, l ∈ insert a (insert b S) →
      l = a ∨ l = b ∨ l ∈ S := by
    intro a b S l hl
    rcases Finset.mem_insert.1 hl with h1 | h1
    · exact Or.inl h1
    · rcases Finset.mem_insert.1 h1 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  have hq1 : q' ≤ q := by
    have hq : q ∈ insert q' (insert p' T') := by
      rw [← h]
      exact Finset.mem_insert_self _ _
    rcases hmem hq with h1 | h1 | h1
    · exact le_of_eq h1.symm
    · rw [h1]
      exact le_of_lt hqp'
    · exact le_of_lt (lt_trans hqp' (hT' q h1))
  have hq2 : q ≤ q' := by
    have hq : q' ∈ insert q (insert p T) := by
      rw [h]
      exact Finset.mem_insert_self _ _
    rcases hmem hq with h1 | h1 | h1
    · exact le_of_eq h1.symm
    · rw [h1]
      exact le_of_lt hqp
    · exact le_of_lt (lt_trans hqp (hT q' h1))
  have hqq : q = q' := le_antisymm hq2 hq1
  have hp1 : p' ≤ p := by
    have hp : p ∈ insert q' (insert p' T') := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases hmem hp with h1 | h1 | h1
    · rw [← hqq] at h1
      exact absurd h1 (ne_of_gt hqp)
    · exact le_of_eq h1.symm
    · exact le_of_lt (hT' p h1)
  have hp2 : p ≤ p' := by
    have hp : p' ∈ insert q (insert p T) := by
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases hmem hp with h1 | h1 | h1
    · rw [hqq] at h1
      exact absurd h1 (ne_of_gt hqp')
    · exact le_of_eq h1.symm
    · exact le_of_lt (hT p' h1)
  have hpp : p = p' := le_antisymm hp2 hp1
  refine ⟨hqq, hpp, ?_⟩
  ext l
  constructor
  · intro hl
    have hl' : l ∈ insert q' (insert p' T') := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)
    have hpl := hT l hl
    rcases hmem hl' with h1 | h1 | h1
    · rw [h1, ← hqq] at hpl
      exact absurd (lt_trans hqp hpl) (lt_irrefl _)
    · rw [h1, ← hpp] at hpl
      exact absurd hpl (lt_irrefl _)
    · exact h1
  · intro hl
    have hl' : l ∈ insert q (insert p T) := by
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)
    have hpl := hT' l hl
    rcases hmem hl' with h1 | h1 | h1
    · rw [h1, hqq] at hpl
      exact absurd (lt_trans hqp' hpl) (lt_irrefl _)
    · rw [h1, hpp] at hpl
      exact absurd hpl (lt_irrefl _)
    · exact h1

end RootJobs

/-! ## 10. Affine solution sets (C8-R12, C8-R6 (b); L15) -/

section Affine

variable {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N]
  [Module (ZMod 2) N]

/-- The solutions of `A T = t` are `a₀ + ker A` for any particular solution `a₀`. -/
theorem affine_solutions (A : M →ₗ[ZMod 2] N) {a₀ : M} {t : N} (h : A a₀ = t) (T : M) :
    A T = t ↔ ∃ k ∈ LinearMap.ker A, T = a₀ + k := by
  constructor
  · intro hT
    refine ⟨T - a₀, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hT, h, sub_self]
  · rintro ⟨k, hk, rfl⟩
    rw [map_add, h, LinearMap.mem_ker.1 hk, add_zero]

/-- Over `GF(2)` the span of a finite family is the set of its subset sums: a walk over
all `2^n` subsets of a basis of the kernel (`8S:210–214`, `8S:377–386`) visits every
element of the kernel.  (That `Linear::build` returns a basis of the kernel and `solve` a
particular solution is a statement about the C++ and is not formalized.) -/
theorem mem_span_range_iff_subset_sum {n : ℕ} (b : Fin n → M) (x : M) :
    x ∈ Submodule.span (ZMod 2) (Set.range b) ↔ ∃ s : Finset (Fin n), x = ∑ i ∈ s, b i := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hx
    refine ⟨Finset.univ.filter fun i => c i ≠ 0, ?_⟩
    rw [← hc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases zmod2_cases (c i) with h0 | h1
    · rw [h0, zero_smul, ite_eq_right (fun h => h rfl)]
    · rw [h1, one_smul, ite_eq_left one_ne_zero]
  · rintro ⟨s, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)

end Affine

/-! ## 11. The local listing (C8-R10, C9-R10; L14) -/

section Listing

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- `T` is a solution of the call `rec(sig, w, ban, left)`: a set of columns outside `ban`,
of size at most `left`, that cancels the residual `sig` on the known cells
(`Sol` in C8-R10).  `V` is the set of rows of the KNOWN cells of the slice, `ends q` the
rows containing column `q`, `syn ends T` the syndrome of `T`. -/
def IsSol (ends : C → Finset V) (sig : V → ZMod 2) (ban : Finset C) (left : ℕ)
    (T : Finset C) : Prop :=
  Disjoint T ban ∧ T.card ≤ left ∧ sig + syn ends T = 0

/-- The branching loop of `rec` (`8S:250–252` and `8S:257–259`): run through a list of
candidate columns; a candidate outside `ban` is banned and added to `w`, and the recursive
call `r` is made with the bans accumulated so far (the earlier siblings stay banned);
`w` is restored afterwards. -/
def branchLoop (ends : C → Finset V)
    (r : (V → ZMod 2) → Finset C → Finset C → Finset (Finset C)) (sig : V → ZMod 2)
    (w : Finset C) : List C → Finset C → Finset (Finset C)
  | [], _ => ∅
  | q :: qs, ban =>
    if q ∈ ban then branchLoop ends r sig w qs ban
    else r (sig + indicator (ends q)) (insert q w) (insert q ban)
      ∪ branchLoop ends r sig w qs (insert q ban)

/-- What a shortcut does: with `some A` the call emits `w ∪ T` for `T ∈ A` and returns;
with `none` the generic code `dflt` runs. -/
def applySc (o : Option (Finset (Finset C))) (w : Finset C) (dflt : Finset (Finset C)) :
    Finset (Finset C) :=
  match o with
  | some A => A.image (fun T => w ∪ T)
  | none => dflt

theorem applySc_none (w : Finset C) (dflt : Finset (Finset C)) : applySc none w dflt = dflt :=
  rfl

theorem applySc_some (A : Finset (Finset C)) (w : Finset C) (dflt : Finset (Finset C)) :
    applySc (some A) w dflt = A.image (fun T => w ∪ T) :=
  rfl

/-- **Model of `Listing::rec` (`8S:216–260`, `9S:179–223`).**  The result is the set of
words passed to `emit`.
* `sc sig ban left` models the blocks that may answer a call directly and return
  (`8S:217` stop rule, `8S:218–220` affine kernel, `8S:221–228` filter stop rule,
  `8S:229–245` dictionary): `some A` = "emit `w ∪ T` for `T ∈ A`, return".
* `left = 0`: `emit(w)` (`8S:246`).
* residual nonzero on a known cell: branch over `pick sig`, the list `inc[e][t]` of the
  columns through the selected odd row (`8S:247–254`).
* all known cells closed: `emit(w)`, then try to extend by every unbanned column of the
  slice in the order of the list `all` (`8S:255–259`). -/
def listing (ends : C → Finset V) (pick : (V → ZMod 2) → List C) (all : List C)
    (sc : (V → ZMod 2) → Finset C → ℕ → Option (Finset (Finset C))) :
    ℕ → (V → ZMod 2) → Finset C → Finset C → Finset (Finset C)
  | 0, sig, w, ban => applySc (sc sig ban 0) w {w}
  | left + 1, sig, w, ban =>
    applySc (sc sig ban (left + 1)) w
      (if sig = 0 then
        insert w (branchLoop ends (listing ends pick all sc left) sig w all ban)
      else branchLoop ends (listing ends pick all sc left) sig w (pick sig) ban)

omit [Fintype V] in
/-- One loop finds every solution that contains one of its candidates: the solution is
reached in the branch of the FIRST candidate it contains (sibling exclusion with
accumulated bans). -/
theorem mem_branchLoop (ends : C → Finset V)
    (r : (V → ZMod 2) → Finset C → Finset C → Finset (Finset C)) (left : ℕ)
    (hr : ∀ sig w ban T, IsSol ends sig ban left T → w ∪ T ∈ r sig w ban)
    (sig : V → ZMod 2) (w : Finset C) :
    ∀ (qs : List C) (ban T : Finset C), IsSol ends sig ban (left + 1) T →
      (∃ q ∈ qs, q ∈ T) → w ∪ T ∈ branchLoop ends r sig w qs ban := by
  intro qs
  induction qs with
  | nil =>
    intro ban T _ hex
    obtain ⟨q, hq, _⟩ := hex
    cases hq
  | cons q qs ih =>
    intro ban T hT hex
    obtain ⟨hdis, hcard, hres⟩ := hT
    rw [branchLoop]
    by_cases hqb : q ∈ ban
    · rw [ite_eq_left hqb]
      apply ih ban T ⟨hdis, hcard, hres⟩
      obtain ⟨q', hq', hq'T⟩ := hex
      rcases List.mem_cons.1 hq' with h | h
      · rw [h] at hq'T
        exact absurd hqb (Finset.disjoint_left.1 hdis hq'T)
      · exact ⟨q', h, hq'T⟩
    · rw [ite_eq_right hqb]
      by_cases hqT : q ∈ T
      · apply Finset.mem_union_left
        have hsol : IsSol ends (sig + indicator (ends q)) (insert q ban) left (T.erase q) := by
          refine ⟨?_, ?_, ?_⟩
          · refine Finset.disjoint_left.2 ?_
            intro a ha ha'
            obtain ⟨haq, haT⟩ := Finset.mem_erase.1 ha
            rcases Finset.mem_insert.1 ha' with h | h
            · exact haq h
            · exact Finset.disjoint_left.1 hdis haT h
          · have := Finset.card_erase_add_one hqT
            omega
          · have h1 : syn ends T = indicator (ends q) + syn ends (T.erase q) := by
              unfold syn
              exact (Finset.add_sum_erase T _ hqT).symm
            rw [h1, ← add_assoc] at hres
            exact hres
        have h2 : insert q w ∪ T.erase q = w ∪ T := by
          ext a
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((h | h) | ⟨_, h⟩)
            · rw [h]
              exact Or.inr hqT
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · by_cases haq : a = q
              · exact Or.inl (Or.inl haq)
              · exact Or.inr ⟨haq, h⟩
        have h3 := hr _ (insert q w) _ _ hsol
        rw [h2] at h3
        exact h3
      · apply Finset.mem_union_right
        apply ih (insert q ban) T
        · refine ⟨?_, hcard, hres⟩
          refine Finset.disjoint_left.2 ?_
          intro a ha ha'
          rcases Finset.mem_insert.1 ha' with h | h
          · rw [h] at ha
            exact hqT ha
          · exact Finset.disjoint_left.1 hdis ha h
        · obtain ⟨q', hq', hq'T⟩ := hex
          rcases List.mem_cons.1 hq' with h | h
          · rw [h] at hq'T
            exact absurd hq'T hqT
          · exact ⟨q', h, hq'T⟩

/-- **Listing lemma (C8-R10, C9-R10).**  Assume
* every shortcut is complete: if `sc sig ban left = some A` then `A` contains every
  solution of that call (this is the content of C8-R11, C8-R12, C8-R13/14 and C8-R16 for
  the respective block; it is a hypothesis here);
* for a nonzero residual, `pick sig` contains every column through some row `x` with
  `sig x ≠ 0` (`inc[e][t]` lists all local qubits incident to the selected row);
* `all` contains every column.
Then the call `rec(sig, w, ban, left)` emits `w ∪ T` for EVERY solution `T` of the call.
Nothing is assumed about the order of the lists, and `w ⊆ ban` is not needed.  (The
emitted set may contain further words; `accept` re-checks every emitted word, C8-R9.) -/
theorem listing_complete (ends : C → Finset V) (pick : (V → ZMod 2) → List C) (all : List C)
    (sc : (V → ZMod 2) → Finset C → ℕ → Option (Finset (Finset C)))
    (hsc : ∀ sig ban left A, sc sig ban left = some A → ∀ T, IsSol ends sig ban left T → T ∈ A)
    (hpick : ∀ sig : V → ZMod 2, sig ≠ 0 → ∃ x, sig x ≠ 0 ∧ ∀ q, x ∈ ends q → q ∈ pick sig)
    (hall : ∀ q, q ∈ all) :
    ∀ (left : ℕ) (sig : V → ZMod 2) (w ban T : Finset C), IsSol ends sig ban left T →
      w ∪ T ∈ listing ends pick all sc left sig w ban := by
  intro left
  induction left with
  | zero =>
    intro sig w ban T hT
    rw [listing]
    cases h : sc sig ban 0 with
    | some A =>
      rw [applySc_some]
      exact Finset.mem_image.2 ⟨T, hsc _ _ _ _ h T hT, rfl⟩
    | none =>
      rw [applySc_none]
      have hT0 : T = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hT.2.1)
      rw [hT0, Finset.union_empty]
      exact Finset.mem_singleton_self w
  | succ left ih =>
    intro sig w ban T hT
    rw [listing]
    cases h : sc sig ban (left + 1) with
    | some A =>
      rw [applySc_some]
      exact Finset.mem_image.2 ⟨T, hsc _ _ _ _ h T hT, rfl⟩
    | none =>
      rw [applySc_none]
      by_cases hsig : sig = 0
      · rw [ite_eq_left hsig]
        by_cases hT0 : T = ∅
        · rw [hT0, Finset.union_empty]
          exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hT0
          exact mem_branchLoop ends _ left ih sig w all ban T hT ⟨q, hall q, hq⟩
      · rw [ite_eq_right hsig]
        obtain ⟨x, hx, hinc⟩ := hpick sig hsig
        have h1 : syn ends T x ≠ 0 := by
          intro h0
          have h2 := congrFun hT.2.2 x
          rw [Pi.add_apply, Pi.zero_apply, h0, add_zero] at h2
          exact hx h2
        obtain ⟨q, hqT, hxq⟩ := exists_of_mem_supp_syn (mem_supp.2 h1)
        exact mem_branchLoop ends _ left ih sig w (pick sig) ban T hT ⟨q, hinc q hxq, hqT⟩

end Listing

/-! ## 12. `cover` returns exactly `|t| - ν(G[t])` (C8-R15, L9)

Not needed for the soundness of the search (`CoverCert.le_card` is), but it is what the
catalogue states.  `CoverRun` records the steps of `cover` with their exact values.
-/

section CoverExact

variable {V : Type*} [DecidableEq V]

theorem IsMatching.mono {adj : V → V → Prop} {t t' : Finset V} {Mt : Finset (Finset V)}
    (h : IsMatching adj t Mt) (ht : t ⊆ t') : IsMatching adj t' Mt := by
  refine ⟨?_, h.2⟩
  intro e he
  obtain ⟨x, y, hxy, hx, hy, ha, heq⟩ := h.1 e he
  exact ⟨x, y, hxy, ht hx, ht hy, ha, heq⟩

/-- Adding the edge `{v, u}` to a matching of `t ∖ {v, u}`. -/
theorem IsMatching.insert_pair {adj : V → V → Prop} {t : Finset V} {v u : V}
    {Mt : Finset (Finset V)} (hv : v ∈ t) (hu : u ∈ t) (huv : u ≠ v) (hadj : adj v u)
    (h : IsMatching adj ((t.erase v).erase u) Mt) :
    IsMatching adj t (insert {v, u} Mt) ∧ ({v, u} : Finset V) ∉ Mt := by
  have hdis : ∀ e ∈ Mt, Disjoint ({v, u} : Finset V) e := by
    intro e he
    obtain ⟨x, y, _, hx, hy, _, heq⟩ := h.1 e he
    rw [heq]
    refine Finset.disjoint_left.2 ?_
    intro a ha ha'
    have hax : a ∈ (t.erase v).erase u := by
      rcases Finset.mem_insert.1 ha' with h1 | h1
      · rw [h1]
        exact hx
      · rw [Finset.mem_singleton.1 h1]
        exact hy
    obtain ⟨hau, hav'⟩ := Finset.mem_erase.1 hax
    obtain ⟨hav, _⟩ := Finset.mem_erase.1 hav'
    rcases Finset.mem_insert.1 ha with h1 | h1
    · exact hav h1
    · exact hau (Finset.mem_singleton.1 h1)
  have hnot : ({v, u} : Finset V) ∉ Mt := by
    intro hmem
    exact Finset.disjoint_left.1 (hdis _ hmem) (Finset.mem_insert_self v {u})
      (Finset.mem_insert_self v {u})
  refine ⟨⟨?_, ?_⟩, hnot⟩
  · intro e he
    rcases Finset.mem_insert.1 he with h1 | h1
    · exact ⟨v, u, Ne.symm huv, hv, hu, hadj, h1⟩
    · obtain ⟨x, y, hxy, hx, hy, ha, heq⟩ := h.1 e h1
      have hsub : (t.erase v).erase u ⊆ t :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      exact ⟨x, y, hxy, hsub hx, hsub hy, ha, heq⟩
  · intro e he e' he' hne
    rcases Finset.mem_insert.1 he with h1 | h1 <;> rcases Finset.mem_insert.1 he' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]
      exact hdis e' h2
    · rw [h2]
      exact (hdis e h1).symm
    · exact h.2 e h1 e' h2 hne

/-- **The run of `cover` (`8S:103–120`) with exact values.**
* `empty`: `cover(∅) = 0`.
* `single`: `v` has no neighbour in `t`: `1 + cover(t ∖ {v})` (`8S:111`).
* `leaf`: `v` has exactly one neighbour `u` in `t`: `1 + cover(t ∖ {v, u})` (`8S:113`).
* `early`: for some neighbour `u`, `1 + cover(t ∖ {v, u})` equals `⌈|t|/2⌉` and is returned
  at once (`8S:117`).
* `full`: `1 + m`, `m` the minimum of `cover(t ∖ {v})` and of `cover(t ∖ {v, u})` over all
  neighbours `u` of `v` in `t` (`8S:119`). -/
inductive CoverRun (adj : V → V → Prop) : Finset V → ℕ → Prop
  | empty : CoverRun adj ∅ 0
  | single (t : Finset V) (v : V) (d : ℕ) (hv : v ∈ t) (hiso : ∀ u ∈ t, u ≠ v → ¬ adj v u)
      (h : CoverRun adj (t.erase v) d) : CoverRun adj t (d + 1)
  | leaf (t : Finset V) (v u : V) (d : ℕ) (hv : v ∈ t) (hu : u ∈ t) (huv : u ≠ v)
      (hadj : adj v u) (honly : ∀ u' ∈ t, u' ≠ v → adj v u' → u' = u)
      (h : CoverRun adj ((t.erase v).erase u) d) : CoverRun adj t (d + 1)
  | early (t : Finset V) (v u : V) (d : ℕ) (hv : v ∈ t) (hu : u ∈ t) (huv : u ≠ v)
      (hadj : adj v u) (h : CoverRun adj ((t.erase v).erase u) d)
      (hideal : d + 1 = (t.card + 1) / 2) : CoverRun adj t (d + 1)
  | full (t : Finset V) (v : V) (d₀ : ℕ) (d : V → ℕ) (m : ℕ) (hv : v ∈ t)
      (h₀ : CoverRun adj (t.erase v) d₀)
      (h : ∀ u ∈ t, u ≠ v → adj v u → CoverRun adj ((t.erase v).erase u) (d u))
      (hm₀ : m ≤ d₀) (hm : ∀ u ∈ t, u ≠ v → adj v u → m ≤ d u)
      (hatt : m = d₀ ∨ ∃ u ∈ t, u ≠ v ∧ adj v u ∧ m = d u) : CoverRun adj t (m + 1)

/-- Every run of `cover` is a certificate, so `CoverCert.le_card` applies to its value. -/
theorem CoverRun.toCert {adj : V → V → Prop} {t : Finset V} {d : ℕ} (h : CoverRun adj t d) :
    CoverCert adj t d := by
  induction h with
  | empty => exact CoverCert.empty
  | single t v d hv hiso _ ih => exact CoverCert.single hv hiso ih
  | leaf t v u d hv hu huv hadj honly _ ih => exact CoverCert.leaf hv hu huv hadj honly ih
  | early t v u d hv hu huv hadj _ hideal _ =>
    rw [hideal]
    exact CoverCert.ideal t
  | full t v d₀ d m hv _ _ hm₀ hm _ ih₀ ih => exact CoverCert.branch t v d₀ d m hv ih₀ ih hm₀ hm

theorem exists_matching_step {adj : V → V → Prop} {t : Finset V} {v u : V} {d : ℕ}
    (hv : v ∈ t) (hu : u ∈ t) (huv : u ≠ v) (hadj : adj v u)
    (ih : ∃ Mt, IsMatching adj ((t.erase v).erase u) Mt ∧
      d + Mt.card = ((t.erase v).erase u).card) :
    ∃ Mt, IsMatching adj t Mt ∧ d + 1 + Mt.card = t.card := by
  obtain ⟨Mt, hM, hc⟩ := ih
  obtain ⟨hM', hnot⟩ := IsMatching.insert_pair hv hu huv hadj hM
  refine ⟨insert {v, u} Mt, hM', ?_⟩
  rw [Finset.card_insert_of_notMem hnot]
  have h1 := Finset.card_erase_add_one hv
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨huv, hu⟩)
  omega

/-- The value of `cover` is attained: there is a matching `Mt` of `G[t]` with
`cover(t) = |t| - |Mt|`. -/
theorem CoverRun.exists_matching {adj : V → V → Prop} {t : Finset V} {d : ℕ}
    (h : CoverRun adj t d) : ∃ Mt, IsMatching adj t Mt ∧ d + Mt.card = t.card := by
  induction h with
  | empty =>
    refine ⟨∅, ⟨?_, ?_⟩, rfl⟩
    · intro e he
      exact absurd he (Finset.notMem_empty e)
    · intro e he
      exact absurd he (Finset.notMem_empty e)
  | single t v d hv _ _ ih =>
    obtain ⟨Mt, hM, hc⟩ := ih
    refine ⟨Mt, hM.mono (Finset.erase_subset _ _), ?_⟩
    have := Finset.card_erase_add_one hv
    omega
  | leaf t v u d hv hu huv hadj _ _ ih => exact exists_matching_step hv hu huv hadj ih
  | early t v u d hv hu huv hadj _ _ ih => exact exists_matching_step hv hu huv hadj ih
  | full t v d₀ d m hv _ _ _ _ hatt ih₀ ih =>
    rcases hatt with h | ⟨u, hu, huv, hadj, h⟩
    · obtain ⟨Mt, hM, hc⟩ := ih₀
      refine ⟨Mt, hM.mono (Finset.erase_subset _ _), ?_⟩
      have := Finset.card_erase_add_one hv
      omega
    · rw [h]
      exact exists_matching_step hv hu huv hadj (ih u hu huv hadj)

/-- No certified value exceeds `|t| - |Mt|` for any matching `Mt` (for a symmetric `adj`).
Proof: a matching together with one single column per unmatched row is a cover of `t` by
`|t| - |Mt|` columns, so `CoverCert.le_card` applies. -/
theorem CoverCert.add_matching_le {adj : V → V → Prop} (hsymm : ∀ x y, adj x y → adj y x)
    {t : Finset V} {d : ℕ} (hcert : CoverCert adj t d) {Mt : Finset (Finset V)}
    (hM : IsMatching adj t Mt) : d + Mt.card ≤ t.card := by
  have hsubM : Mt.biUnion (fun e => e) ⊆ t := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a, b, _, ha, hb, _, heq⟩ := hM.1 e he
    rw [heq] at hxe
    rcases Finset.mem_insert.1 hxe with h1 | h1
    · rw [h1]
      exact ha
    · rw [Finset.mem_singleton.1 h1]
      exact hb
  have hcardM : (Mt.biUnion (fun e => e)).card = 2 * Mt.card := by
    rw [Finset.card_biUnion (fun e he e' he' hne =>
      hM.2 e (Finset.mem_coe.1 he) e' (Finset.mem_coe.1 he') hne)]
    have h2 : ∀ e ∈ Mt, e.card = 2 := by
      intro e he
      obtain ⟨a, b, hab, _, _, _, heq⟩ := hM.1 e he
      exact Finset.card_eq_two.2 ⟨a, b, hab, heq⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hT : (Mt ∪ (t \ Mt.biUnion (fun e => e)).image (fun x => ({x} : Finset V))).card
      ≤ Mt.card + (t.card - 2 * Mt.card) := by
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ?_ _)
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_sdiff_of_subset hsubM, hcardM]
  have h3 := Finset.card_le_card hsubM
  rw [hcardM] at h3
  have hle := hcert.le_card (C := Finset V) (fun c => c)
    (Mt ∪ (t \ Mt.biUnion (fun e => e)).image (fun x => ({x} : Finset V))) ?_ ?_ ?_
  · omega
  · intro c hc
    show (c ∩ t).card ≤ 2
    rcases Finset.mem_union.1 hc with h1 | h1
    · obtain ⟨a, b, hab, _, _, _, heq⟩ := hM.1 c h1
      have h4 : c.card = 2 := Finset.card_eq_two.2 ⟨a, b, hab, heq⟩
      have h5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := c) (s₂ := t))
      omega
    · obtain ⟨x, _, hxc⟩ := Finset.mem_image.1 h1
      have h5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := c) (s₂ := t))
      rw [← hxc, Finset.card_singleton] at h5
      rw [← hxc]
      omega
  · intro c hc x hx y hy _ _ hxy
    have hx' : x ∈ c := hx
    have hy' : y ∈ c := hy
    rcases Finset.mem_union.1 hc with h1 | h1
    · obtain ⟨a, b, _, _, _, hab, heq⟩ := hM.1 c h1
      rw [heq] at hx' hy'
      rcases Finset.mem_insert.1 hx' with h4 | h4 <;> rcases Finset.mem_insert.1 hy' with h5 | h5
      · exact absurd (h4.trans h5.symm) hxy
      · rw [h4, Finset.mem_singleton.1 h5]
        exact hab
      · rw [Finset.mem_singleton.1 h4, h5]
        exact hsymm a b hab
      · exact absurd ((Finset.mem_singleton.1 h4).trans (Finset.mem_singleton.1 h5).symm) hxy
    · obtain ⟨z, _, hzc⟩ := Finset.mem_image.1 h1
      rw [← hzc] at hx' hy'
      exact absurd ((Finset.mem_singleton.1 hx').trans (Finset.mem_singleton.1 hy').symm) hxy
  · intro x hx
    by_cases hxM : x ∈ Mt.biUnion (fun e => e)
    · obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hxM
      exact ⟨e, Finset.mem_union_left _ he, hxe⟩
    · refine ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, ?_, rfl⟩),
        Finset.mem_singleton_self x⟩
      exact Finset.mem_sdiff.2 ⟨hx, hxM⟩

/-- **`cover` is exact (C8-R15, L9).**  For a symmetric adjacency relation, the value that
a run of `cover` returns for `t` is `|t| - ν`, where `ν` is the matching number of `G[t]`
(the size of a largest matching). -/
theorem CoverRun.add_matchingNumber_eq {adj : V → V → Prop} (hsymm : ∀ x y, adj x y → adj y x)
    {t : Finset V} {d : ℕ} (h : CoverRun adj t d) {ν : ℕ}
    (hν : ∀ Mt, IsMatching adj t Mt → Mt.card ≤ ν) (hν' : ∃ Mt, IsMatching adj t Mt ∧ Mt.card = ν) :
    d + ν = t.card := by
  obtain ⟨Mt, hM, hc⟩ := h.exists_matching
  obtain ⟨Mt', hM', hc'⟩ := hν'
  have h1 := h.toCert.add_matching_le hsymm hM'
  have h2 := hν Mt hM
  omega

end CoverExact

/-! ## 13. Final row-space test (C8-R19, C9-R18)

The elimination loop itself (`8S:317–325`, `8S:43–49`) is not modelled.  The two lemmas
below are the mathematics it rests on, one for each direction of "`nontrivial(w)` iff
`w ∉ rowspace(S)`".
-/

/-- If reducing `w` by pivots that all lie in the stabilizer space ends at zero, then `w`
is in the stabilizer space.  Hence `nontrivial(w)` returns `false` only for stabilizers:
a leaf word outside the row space is always reported.  (That the elimination at
`8S:317–325` stores vectors of the row space is immediate from the code; the converse
direction, needed for a reported WITNESS, is checked independently by the harness.) -/
theorem mem_of_reduces_to_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (S : Submodule (ZMod 2) M) {ι : Type*} (I : Finset ι) (piv : ι → M)
    (hp : ∀ i ∈ I, piv i ∈ S) {w : M} (h : w + ∑ i ∈ I, piv i = 0) : w ∈ S := by
  have h1 : w = -∑ i ∈ I, piv i := eq_neg_of_add_eq_zero_left h
  rw [h1]
  exact S.neg_mem (S.sum_mem hp)

/-- **Echelon property (the other direction of C8-R19; also C8-R6 (b)).**  Let the
pivots `piv i`, `i ∈ I`, have pairwise different leading positions `top i`
(`piv i (top i) = 1` and `piv i` vanishes above `top i`).  Then the sum of the pivots of
any nonempty `I` has its leading position at one of the `top i`.  Consequently
(i) a nonempty subset sum of such vectors is nonzero — the kernel vectors produced with
distinct largest elements are independent — and (ii) every nonzero element of the span
starts at a pivot position, so reducing from the top never stops on a set bit without a
pivot: `nontrivial(w)` returns `true` only for words outside the row space. -/
theorem exists_top_of_subset_sum {Q ι : Type*} [LinearOrder Q] (I : Finset ι)
    (hI : I.Nonempty) (piv : ι → Q → ZMod 2) (top : ι → Q)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, top i = top j → i = j) (hone : ∀ i ∈ I, piv i (top i) = 1)
    (hzero : ∀ i ∈ I, ∀ q, top i < q → piv i q = 0) :
    ∃ i ∈ I, (∑ j ∈ I, piv j) (top i) = 1 ∧ ∀ q, top i < q → (∑ j ∈ I, piv j) q = 0 := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image I top hI
  refine ⟨i, hi, ?_, ?_⟩
  · rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi]
    · exact hone i hi
    · intro j hj hji
      exact hzero j hj (top i) (lt_of_le_of_ne (hmax j hj) (fun h => hji (hinj j hj i hi h)))
  · intro q hq
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    exact hzero j hj q (lt_of_le_of_lt (hmax j hj) hq)

/-- A nonempty subset sum of vectors with pairwise different leading positions is not
zero. -/
theorem subset_sum_ne_zero {Q ι : Type*} [LinearOrder Q] (I : Finset ι) (hI : I.Nonempty)
    (piv : ι → Q → ZMod 2) (top : ι → Q)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, top i = top j → i = j) (hone : ∀ i ∈ I, piv i (top i) = 1)
    (hzero : ∀ i ∈ I, ∀ q, top i < q → piv i q = 0) : ∑ j ∈ I, piv j ≠ 0 := by
  obtain ⟨i, _, h1, _⟩ := exists_top_of_subset_sum I hI piv top hinj hone hzero
  intro h0
  rw [h0] at h1
  exact zero_ne_one h1

/-! ## 14. The slice-order skeleton of the search (section 3.3 of the catalogue; L19)

A MODEL of `search` / `accept` / `choices` that keeps exactly what the order of the slices
depends on: the set of fixed slices, the word of each fixed slice (an element of an
abstract type `Wd` with a weight), the floors and `spent`.  Everything else that `accept`
does is abstracted into three parameters:
* `gate s v w` — the tests of `accept` and of the listing that are not weight tests: `w` is
  emitted by the listing of slice `v` (C8-R10–R12; at the root also C8-R7, C8-R8), the
  syndrome equalities with the fixed neighbours hold (C8-R9), the stabilizer test passes
  (C8-R4), and for code9 the parity test;
* `floors s v w u` — the floor `positive_lower` that `accept` writes for an unfixed
  neighbour `u` after slice `v` received the word `w` (C8-R13–R16), `0` for other slices;
* `rnd` — the rounding of a floor to the common parity (code9; the identity for code8).
The theorem `search_reaches_target` is the induction along the search path of section 3.3:
it uses the event merge (C8-R18) and the budget bookkeeping (C8-R17) at every state, with
the priorities of that state, and takes the local rules as hypotheses about the target.
It is a statement about this model, not about the C++.
-/

/-- The part of `struct State` (`8S:163–166`) that the slice order depends on. -/
structure SState (ι Wd : Type*) where
  /-- the set of decided slices -/
  fixed : Finset ι
  /-- the word of each decided slice -/
  word : ι → Wd
  /-- the floors `lo[v]` -/
  lo : ι → ℕ
  /-- the weight spent on the decided slices -/
  spent : ℕ

section Skeleton

variable {ι Wd : Type*} [Fintype ι] [LinearOrder ι]

/-- The cap that `choices(s)` computes for the unfixed slice `v`: the procedure `caps` run
on the unfixed slices with the floors and the priorities of the state `s` and the budget
`W - spent`. -/
noncomputable def capsAt (W : ℕ) (prio : Finset ι → ι → ℤ) (s : SState ι Wd) (v : ι)
    (hv : v ∉ s.fixed) : ℤ :=
  haveI : Nonempty {u // u ∉ s.fixed} := ⟨⟨v, hv⟩⟩
  caps (fun u : {u // u ∉ s.fixed} => prio s.fixed u.1) (fun u => (s.lo u.1 : ℤ))
    ((W : ℤ) - s.spent) ⟨v, hv⟩

omit [Fintype ι] in
/-- The floor that `accept` propagates to slice `u` when slice `v` receives weight `k`
(`8S:181–183`). -/
def eventFloor (prio : Finset ι → ι → ℤ) (s : SState ι Wd) (v : ι) (k : ℕ) (u : ι) : ℕ :=
  Int.toNat ((k : ℤ) + prio s.fixed v - prio s.fixed u + if u < v then 1 else 0)

omit [Fintype ι] in
/-- The state that `accept(s, v, w)` passes to `search`. -/
def nextState (wgt : Wd → ℕ) (prio : Finset ι → ι → ℤ)
    (floors : SState ι Wd → ι → Wd → ι → ℕ) (rnd : ℕ → ℕ) (s : SState ι Wd) (v : ι) (w : Wd) :
    SState ι Wd where
  fixed := insert v s.fixed
  word := Function.update s.word v w
  lo := fun u => rnd (max (max (s.lo u) (eventFloor prio s v (wgt w) u)) (floors s v w u))
  spent := s.spent + wgt w

/-- The states on which `search` is called.  `step`: at an explored state `s`, slice `v`
is unfixed and offered by `choices` (`hoff`, `8S:283`), the word `w` has weight at most
the cap (`hcap`, the listing runs with `left = cap`), `accept` does not reject it
(`hlo`, `hW`: `8S:172`; `hgate`; `hneed`: `8S:191–192`). -/
inductive Explored (wgt : Wd → ℕ) (W : ℕ) (prio : Finset ι → ι → ℤ)
    (gate : SState ι Wd → ι → Wd → Prop) (floors : SState ι Wd → ι → Wd → ι → ℕ)
    (rnd : ℕ → ℕ) (roots : Set (SState ι Wd)) : SState ι Wd → Prop
  | root (s : SState ι Wd) (h : s ∈ roots) : Explored wgt W prio gate floors rnd roots s
  | step (s : SState ι Wd) (v : ι) (w : Wd)
      (hs : Explored wgt W prio gate floors rnd roots s) (hv : v ∉ s.fixed)
      (hoff : (s.lo v : ℤ) ≤ capsAt W prio s v hv)
      (hcap : (wgt w : ℤ) ≤ capsAt W prio s v hv)
      (hlo : s.lo v ≤ wgt w) (hW : wgt w + s.spent ≤ W) (hgate : gate s v w)
      (hneed : (nextState wgt prio floors rnd s v w).spent
        + ∑ u ∈ (nextState wgt prio floors rnd s v w).fixedᶜ,
            (nextState wgt prio floors rnd s v w).lo u ≤ W) :
      Explored wgt W prio gate floors rnd roots (nextState wgt prio floors rnd s v w)

omit [Fintype ι] [LinearOrder ι] in
/-- Invariant I of section 3.3 (parts 1, 3, 4): the state agrees with the target word `x`
on the fixed slices, `spent` is the weight of that part, and the floors of the unfixed
slices are valid for `x`. -/
def Agrees (wgt : Wd → ℕ) (x : ι → Wd) (s : SState ι Wd) : Prop :=
  (∀ u ∈ s.fixed, s.word u = x u) ∧ s.spent = ∑ u ∈ s.fixed, wgt (x u) ∧
    ∀ u, u ∉ s.fixed → s.lo u ≤ wgt (x u)

omit [Fintype ι] in
/-- `v` is the unfixed slice whose event `(v, |x_v|)` has the least key at state `s`. -/
def IsLeastAt (wgt : Wd → ℕ) (prio : Finset ι → ι → ℤ) (x : ι → Wd) (s : SState ι Wd)
    (v : ι) : Prop :=
  v ∉ s.fixed ∧
    ∀ u, u ∉ s.fixed → key (prio s.fixed) v (wgt (x v)) ≤ key (prio s.fixed) u (wgt (x u))

/-- One step along the path of the target: at an explored state that agrees with `x` and
is not a leaf, `search` calls `accept` with the word `x v` of the least-key slice `v`,
`accept` passes it, and the new state agrees with `x` again. -/
theorem step_agrees (wgt : Wd → ℕ) (W : ℕ) (prio : Finset ι → ι → ℤ)
    (gate : SState ι Wd → ι → Wd → Prop) (floors : SState ι Wd → ι → Wd → ι → ℕ)
    (rnd : ℕ → ℕ) (roots : Set (SState ι Wd)) (x : ι → Wd) (hxW : ∑ u, wgt (x u) ≤ W)
    (hgate : ∀ s v, Agrees wgt x s → IsLeastAt wgt prio x s v → gate s v (x v))
    (hfloor : ∀ s v u, Agrees wgt x s → IsLeastAt wgt prio x s v → u ∉ s.fixed → u ≠ v →
      floors s v (x v) u ≤ wgt (x u))
    (hrnd : ∀ s u, Agrees wgt x s → u ∉ s.fixed → ∀ a, a ≤ wgt (x u) → rnd a ≤ wgt (x u))
    (s : SState ι Wd) (hs : Explored wgt W prio gate floors rnd roots s)
    (hag : Agrees wgt x s) (hne : s.fixed ≠ Finset.univ) :
    ∃ v, v ∉ s.fixed ∧
      Explored wgt W prio gate floors rnd roots (nextState wgt prio floors rnd s v (x v)) ∧
      Agrees wgt x (nextState wgt prio floors rnd s v (x v)) := by
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 ∉ s.fixed := by
    by_contra hcon
    exact hne (Finset.eq_univ_iff_forall.2 (fun u => by_contra (fun hu => hcon ⟨u, hu⟩)))
  have hne' : Nonempty {u // u ∉ s.fixed} := ⟨⟨v0, hv0⟩⟩
  obtain ⟨v', hv'⟩ := exists_least_event (fun u : {u // u ∉ s.fixed} => prio s.fixed u.1)
    (fun u => (wgt (x u.1) : ℤ))
  have hleast : IsLeastAt wgt prio x s v'.1 := by
    refine ⟨v'.2, ?_⟩
    intro u hu
    have h := hv' ⟨u, hu⟩
    rw [key_le_iff] at h ⊢
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  have hsum : ∑ u ∈ s.fixedᶜ, wgt (x u) = ∑ u : {u // u ∉ s.fixed}, wgt (x u.1) :=
    Finset.sum_subtype s.fixedᶜ (fun u => Finset.mem_compl) (fun u => wgt (x u))
  have hW' : s.spent + ∑ u : {u // u ∉ s.fixed}, wgt (x u.1) ≤ W := by
    rw [← hsum, hag.2.1, Finset.sum_add_sum_compl]
    exact hxW
  obtain ⟨_, c2, c3, c4, c5⟩ := event_merge_nat
    (fun u : {u // u ∉ s.fixed} => prio s.fixed u.1) (fun u => s.lo u.1)
    (fun u => wgt (x u.1)) W s.spent (fun u => hag.2.2 u.1 u.2) hW' v' hv'
  have hag' : Agrees wgt x (nextState wgt prio floors rnd s v'.1 (x v'.1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      have hu' : u ∈ insert v'.1 s.fixed := hu
      show Function.update s.word v'.1 (x v'.1) u = x u
      by_cases huv : u = v'.1
      · rw [huv, Function.update_self]
      · rw [Function.update_of_ne huv]
        rcases Finset.mem_insert.1 hu' with h | h
        · exact absurd h huv
        · exact hag.1 u h
    · show s.spent + wgt (x v'.1) = ∑ u ∈ insert v'.1 s.fixed, wgt (x u)
      rw [Finset.sum_insert v'.2, hag.2.1, add_comm]
    · intro u hu
      have hu' : u ∉ insert v'.1 s.fixed := hu
      have huv : u ≠ v'.1 := fun h => hu' (by rw [h]; exact Finset.mem_insert_self _ _)
      have hus : u ∉ s.fixed := fun h => hu' (Finset.mem_insert_of_mem h)
      show rnd (max (max (s.lo u) (eventFloor prio s v'.1 (wgt (x v'.1)) u))
        (floors s v'.1 (x v'.1) u)) ≤ wgt (x u)
      apply hrnd s u hag hus
      have h5 : max ((s.lo u : ℕ) : ℤ) ((wgt (x v'.1) : ℤ) + prio s.fixed v'.1 - prio s.fixed u
          + if (⟨u, hus⟩ : {u // u ∉ s.fixed}) < v' then 1 else 0) ≤ (wgt (x u) : ℤ) :=
        c5 ⟨u, hus⟩ (fun h => huv (congrArg Subtype.val h))
      have h6 := le_trans (le_max_right _ _) h5
      have he : eventFloor prio s v'.1 (wgt (x v'.1)) u ≤ wgt (x u) := by
        unfold eventFloor
        by_cases hlt : u < v'.1
        · have hlt' : (⟨u, hus⟩ : {u // u ∉ s.fixed}) < v' := hlt
          rw [ite_eq_left hlt'] at h6
          rw [ite_eq_left hlt]
          omega
        · have hlt' : ¬ ((⟨u, hus⟩ : {u // u ∉ s.fixed}) < v') := hlt
          rw [ite_eq_right hlt'] at h6
          rw [ite_eq_right hlt]
          omega
      exact max_le (max_le (hag.2.2 u hus) he) (hfloor s v'.1 u hag hleast hus huv)
  refine ⟨v'.1, v'.2, ?_, hag'⟩
  refine Explored.step s v'.1 (x v'.1) hs v'.2 c2 c3 c4.1 c4.2 (hgate s v'.1 hag hleast) ?_
  have h7 := floors_add (fun u => wgt (x u)) (nextState wgt prio floors rnd s v'.1 (x v'.1)).lo
    (nextState wgt prio floors rnd s v'.1 (x v'.1)).fixed hag'.2.2
  rw [← hag'.2.1] at h7
  exact le_trans h7 hxW

/-- **Completeness of the slice-order skeleton (section 3.3, Case 2; L19 for this
search).**  Let `x` assign a word to every slice, of total weight `≤ W`.  Assume
* `hroot`: some root state agrees with `x` (its fixed slices carry the words of `x` — the
  empty words of the inactive slices — and its floors are valid for `x`: C8-R5, C8-R13–16);
* `hgate`: at every state that agrees with `x`, the word `x v` of the least-key slice `v`
  passes the listing and the non-weight tests of `accept`
  (C8-R1, C8-R4, C8-R7–R12 for the target word);
* `hfloor`: the floors that `accept` then writes are valid for `x` (C8-R13–R16);
* `hrnd`: rounding keeps floors valid for `x` (C9-R14; trivial for code8).
Then `search` is called on a leaf state — all slices fixed — whose words are exactly `x`,
so the final row-space test (C8-R19) sees the assembled word.

The event merge is applied afresh at every state with the floors and priorities of that
state; the theorem shows that the floors it propagates stay valid along the whole path,
which is the "induction along the search" of C8-R18.  No property of `x` beyond the
hypotheses is used (no minimality, no symmetry: those enter through `hgate`). -/
theorem search_reaches_target (wgt : Wd → ℕ) (W : ℕ) (prio : Finset ι → ι → ℤ)
    (gate : SState ι Wd → ι → Wd → Prop) (floors : SState ι Wd → ι → Wd → ι → ℕ)
    (rnd : ℕ → ℕ) (roots : Set (SState ι Wd)) (x : ι → Wd) (hxW : ∑ u, wgt (x u) ≤ W)
    (hroot : ∃ s ∈ roots, Agrees wgt x s)
    (hgate : ∀ s v, Agrees wgt x s → IsLeastAt wgt prio x s v → gate s v (x v))
    (hfloor : ∀ s v u, Agrees wgt x s → IsLeastAt wgt prio x s v → u ∉ s.fixed → u ≠ v →
      floors s v (x v) u ≤ wgt (x u))
    (hrnd : ∀ s u, Agrees wgt x s → u ∉ s.fixed → ∀ a, a ≤ wgt (x u) → rnd a ≤ wgt (x u)) :
    ∃ s, Explored wgt W prio gate floors rnd roots s ∧ s.fixed = Finset.univ ∧
      ∀ u, s.word u = x u := by
  obtain ⟨s0, hs0, hag0⟩ := hroot
  have main : ∀ k : ℕ, ∀ s : SState ι Wd, Explored wgt W prio gate floors rnd roots s →
      Agrees wgt x s → (s.fixedᶜ).card = k →
      ∃ s', Explored wgt W prio gate floors rnd roots s' ∧ s'.fixed = Finset.univ ∧
        Agrees wgt x s' := by
    intro k
    induction k with
    | zero =>
      intro s hs hag hk
      refine ⟨s, hs, ?_, hag⟩
      have h0 : s.fixedᶜ = ∅ := Finset.card_eq_zero.1 hk
      apply Finset.eq_univ_iff_forall.2
      intro u
      by_contra hu
      have h1 : u ∈ s.fixedᶜ := Finset.mem_compl.2 hu
      rw [h0] at h1
      exact Finset.notMem_empty u h1
    | succ k ih =>
      intro s hs hag hk
      have hne : s.fixed ≠ Finset.univ := by
        intro h
        rw [h, Finset.compl_univ, Finset.card_empty] at hk
        omega
      obtain ⟨v, hv, hex, hag'⟩ := step_agrees wgt W prio gate floors rnd roots x hxW hgate
        hfloor hrnd s hs hag hne
      apply ih _ hex hag'
      show ((insert v s.fixed)ᶜ).card = k
      rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hv)]
      omega
  obtain ⟨s', hs', hfix, hag'⟩ := main _ s0 (Explored.root s0 hs0) hag0 rfl
  refine ⟨s', hs', hfix, fun u => hag'.1 u ?_⟩
  rw [hfix]
  exact Finset.mem_univ u

end Skeleton

/-! ## 15. From `M`-bit masks to `Z_M` (bit-level companions of L11; C8-R16)

`conv` and `refl` above live on functions `Z_M → R`.  The program works with `M`-bit
integers: bit `i` of a mask is the coefficient of `x^i`.  `product` (`FH:10–14`) forms
the ordinary carry-less product `c` of two masks (degree `≤ 2M - 2`) and folds it once,
`(lo & ALL) ^ (lo >> M) ^ (hi << (64 - M))`, i.e. coefficient `n < M` of the result is
`c_n + c_{n+M}`; `reflected` (`FH:4–9`) sends bit `i` to bit `M - 1 - i`.  The two lemmas
below say that these are `conv` and `refl (-1)`.  `M = m + 1`.  What remains unformalized
is only that the C++ and the `PCLMUL` instruction compute `c` and the shifts as described.
-/

section Fold

variable {R : Type*}

/-- The representative in `0 … m` of `n - i` in `Z_{m+1}`. -/
theorem val_natCast_sub (m n : ℕ) (hn : n < m + 1) (i : ZMod (m + 1)) :
    ((n : ZMod (m + 1)) - i).val = if i.val ≤ n then n - i.val else n + (m + 1) - i.val := by
  have hi : i.val < m + 1 := ZMod.val_lt i
  have hd : ((n : ZMod (m + 1)) - i).val < m + 1 := ZMod.val_lt _
  have h1 : (((n : ZMod (m + 1)) - i) + i).val = n := by
    rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  rw [ZMod.val_add] at h1
  generalize ((n : ZMod (m + 1)) - i).val = d at h1 hd ⊢
  generalize i.val = k at h1 hi ⊢
  by_cases hlt : d + k < m + 1
  · rw [Nat.mod_eq_of_lt hlt] at h1
    split_ifs with h <;> omega
  · have h3 : d + k ≥ m + 1 := Nat.le_of_not_lt hlt
    have h4 : (d + k) % (m + 1) = (d + k - (m + 1)) % (m + 1) := Nat.mod_eq_sub_mod h3
    have h5 : (d + k - (m + 1)) % (m + 1) = d + k - (m + 1) := Nat.mod_eq_of_lt (by omega)
    rw [h4, h5] at h1
    split_ifs with h <;> omega

/-- **Bit reversal is `refl (-1)` (L11, `reflected`).**  With masks read as functions on
`Z_{m+1}`, the reversal `i ↦ M - 1 - i` of the bit positions is `refl` with `r = -1`. -/
theorem refl_neg_one_val (m : ℕ) (a : ℕ → R) (i : ZMod (m + 1)) :
    refl (-1 : ZMod (m + 1)) (fun j => a j.val) i = a (m - i.val) := by
  have h1 : ((m : ℕ) : ZMod (m + 1)) = -1 := by
    have h3 := ZMod.natCast_self (m + 1)
    rw [Nat.cast_add, Nat.cast_one] at h3
    exact eq_neg_of_add_eq_zero_left h3
  show a ((-1 : ZMod (m + 1)) - i).val = a (m - i.val)
  rw [← h1, val_natCast_sub m m (Nat.lt_succ_self m) i,
    ite_eq_left (Nat.lt_succ_iff.1 (ZMod.val_lt i))]

/-- **One fold reduces a product modulo `x^M - 1` (L11, `product`).**  Let `a`, `b` be
coefficient sequences that vanish from index `M = m + 1` on, and let
`c_n = Σ_{i ≤ n} a_i b_{n-i}` be the coefficients of their ordinary product.  Then for
`n < M` the coefficient `n` of the cyclic product `conv` is `c_n + c_{n+M}`. -/
theorem conv_eq_fold [CommSemiring R] (m : ℕ) (a b : ℕ → R) (ha : ∀ i, m + 1 ≤ i → a i = 0)
    (hb : ∀ i, m + 1 ≤ i → b i = 0) (n : ℕ) (hn : n < m + 1) :
    conv (G := ZMod (m + 1)) (fun i => a i.val) (fun i => b i.val) (n : ZMod (m + 1))
      = ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
        + ∑ i ∈ Finset.range (n + (m + 1) + 1), a i * b (n + (m + 1) - i) := by
  have hL : conv (G := ZMod (m + 1)) (fun i => a i.val) (fun i => b i.val) (n : ZMod (m + 1))
      = ∑ k ∈ Finset.range (m + 1), a k * b (if k ≤ n then n - k else n + (m + 1) - k) := by
    have h1 : ∀ i : ZMod (m + 1), a i.val * b ((n : ZMod (m + 1)) - i).val
        = a i.val * b (if i.val ≤ n then n - i.val else n + (m + 1) - i.val) := by
      intro i
      rw [val_natCast_sub m n hn i]
    show ∑ i : ZMod (m + 1), a i.val * b ((n : ZMod (m + 1)) - i).val = _
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    exact Fin.sum_univ_eq_sum_range
      (fun k => a k * b (if k ≤ n then n - k else n + (m + 1) - k)) (m + 1)
  have hA : ∑ i ∈ Finset.range (n + 1), a i * b (n - i)
      = ∑ k ∈ Finset.range (m + 1), if k ≤ n then a k * b (n - k) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext k
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    · intro k _
      rfl
  have hB : ∑ i ∈ Finset.range (n + (m + 1) + 1), a i * b (n + (m + 1) - i)
      = ∑ k ∈ Finset.range (m + 1), if k ≤ n then 0 else a k * b (n + (m + 1) - k) := by
    have h1 : ∑ i ∈ Finset.range (n + (m + 1) + 1), a i * b (n + (m + 1) - i)
        = ∑ i ∈ Finset.range (m + 1), a i * b (n + (m + 1) - i) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro k _ hk
        rw [Finset.mem_range] at hk
        have hk' : m + 1 ≤ k := Nat.le_of_not_lt hk
        rw [ha k hk', zero_mul]
    rw [h1]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ≤ n
    · have hk' : m + 1 ≤ n + (m + 1) - k := by omega
      rw [ite_eq_left hk, hb _ hk', mul_zero]
    · rw [ite_eq_right hk]
  rw [hL, hA, hB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, add_zero]
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, zero_add]

end Fold

end QEDVerify.Code08

/-! ## Axiom audit

Every line below must print only `propext`, `Classical.choice`, `Quot.sound` (or a subset).
`sorryAx` would mean an unfinished proof.
-/

#print axioms QEDVerify.Code08.event_merge
#print axioms QEDVerify.Code08.event_merge_nat
#print axioms QEDVerify.Code08.least_event_mem_initial
#print axioms QEDVerify.Code08.isInitial_capsAfter
#print axioms QEDVerify.Code08.IsInitial.eq_of_card_eq
#print axioms QEDVerify.Code08.floor_of_least
#print axioms QEDVerify.Code08.nextSlice_iff
#print axioms QEDVerify.Code08.least_event_unique
#print axioms QEDVerify.Code08.caps_eq_of_subsingleton
#print axioms QEDVerify.Code08.round_floor_to_parity
#print axioms QEDVerify.Code08.wt_eq_sum_sliceWt
#print axioms QEDVerify.Code08.budget_stop
#print axioms QEDVerify.Code08.budget_remaining
#print axioms QEDVerify.Code08.slice_weight_window
#print axioms QEDVerify.Code08.matching_bound
#print axioms QEDVerify.Code08.isolated_odd_bound
#print axioms QEDVerify.Code08.CoverCert.le_card
#print axioms QEDVerify.Code08.CoverCert.leaf
#print axioms QEDVerify.Code08.wt_syn_mod_two_of_odd
#print axioms QEDVerify.Code08.even_wt_syn_of_even
#print axioms QEDVerify.Code08.wt_syn_le_card
#print axioms QEDVerify.Code08.two_le_card_of_syn_eq_zero
#print axioms QEDVerify.Code08.matching_bound_syn
#print axioms QEDVerify.Code08.isolated_odd_bound_syn
#print axioms QEDVerify.Code08.CoverCert.le_card_syn
#print axioms QEDVerify.Code08.mem_kerOf_iff_cells
#print axioms QEDVerify.Code08.exists_logical_block
#print axioms QEDVerify.Code08.pure_or_mixed
#print axioms QEDVerify.Code08.code8_mixed_masks
#print axioms QEDVerify.Code08.code9_mixed_masks
#print axioms QEDVerify.Code08.common_parity
#print axioms QEDVerify.Code08.parity_consequences
#print axioms QEDVerify.Code08.mixed_weight_ge_four
#print axioms QEDVerify.Code08.const_of_eqvGen
#print axioms QEDVerify.Code08.sliceWt_permute
#print axioms QEDVerify.Code08.exists_shift_normal
#print axioms QEDVerify.Code08.exists_translate_normalAt
#print axioms QEDVerify.Code08.exists_lexMin_translate_normal
#print axioms QEDVerify.Code08.exists_lexMin_translate_normal'
#print axioms QEDVerify.Code08.exists_tauIdx_normal
#print axioms QEDVerify.Code08.le_minTable_iff
#print axioms QEDVerify.Code08.table_le_size
#print axioms QEDVerify.Code08.table_le_size_of_orbit
#print axioms QEDVerify.Code08.filterLower_le_size
#print axioms QEDVerify.Code08.conv_rot_refl_rot
#print axioms QEDVerify.Code08.fingerprint_rot
#print axioms QEDVerify.Code08.ends_shift_of_rows
#print axioms QEDVerify.Code08.syn_image_shift
#print axioms QEDVerify.Code08.pair_filter_floor_shared
#print axioms QEDVerify.Code08.pair_filter_floor
#print axioms QEDVerify.Code08.rowsOnto_of_into
#print axioms QEDVerify.Code08.isAut_ofChecks
#print axioms QEDVerify.Code08.excluded_transport
#print axioms QEDVerify.Code08.excluded_exchange
#print axioms QEDVerify.Code08.packed_le
#print axioms QEDVerify.Code08.packed_majority
#print axioms QEDVerify.Code08.root_job_partition
#print axioms QEDVerify.Code08.root_job_unique
#print axioms QEDVerify.Code08.affine_solutions
#print axioms QEDVerify.Code08.mem_span_range_iff_subset_sum
#print axioms QEDVerify.Code08.listing_complete
#print axioms QEDVerify.Code08.CoverRun.toCert
#print axioms QEDVerify.Code08.CoverRun.exists_matching
#print axioms QEDVerify.Code08.CoverCert.add_matching_le
#print axioms QEDVerify.Code08.CoverRun.add_matchingNumber_eq
#print axioms QEDVerify.Code08.mem_of_reduces_to_zero
#print axioms QEDVerify.Code08.step_agrees
#print axioms QEDVerify.Code08.search_reaches_target
#print axioms QEDVerify.Code08.refl_neg_one_val
#print axioms QEDVerify.Code08.conv_eq_fold
#print axioms QEDVerify.Code08.exists_top_of_subset_sum
#print axioms QEDVerify.Code08.subset_sum_ne_zero
