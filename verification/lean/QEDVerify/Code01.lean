/-
Code-specific pruning rules of the code1 / code2 search (`fast.cpp`, lifted 8×8×8 grid).

See `verification/rules/BY_CODE.md` for rule IDs C1-R1 … C1-R24. Line numbers refer to
`fast.cpp` and `prep.py` in `memory/entries/0002_code1/tools/`.

Model.  The program re-coordinatises the qubits as pairs (slice, position): `A × P`
(`grid[a][p].q`).  A set of qubits is a `Finset (A × P)`.  Every row of the syndrome matrix
is the fibre of one of three maps (C1-R2):

* `Prod.snd : A × P → P`            the position rows (all copies of one position),
* `vtx u    : A × P → A × U`        the U-vertices of the slice graphs (`grid[a][p].u`),
* `vtx v    : A × P → A × V`        the V-vertices of the slice graphs (`grid[a][p].v`).

So "zero syndrome" is "all fibres of the three maps are even" (`FibEven`, proved equivalent
to membership in `kerOf (gridChecks u v)` in `mem_kerOf_gridChecks`, C1-R3; section 13
derives this model from the lifted-grid form of the input, C1-R1/R2).  Most rules need only
one of the three maps; they are stated for an arbitrary map `f : α → β` (section 1) and then
specialised.  Each docstring names the rule it covers and the hypotheses it uses.

Contents.
   1  fibre parities (generic counting)            R4, R11, R12, R17, R21 (cores)
   2  slices and positions                          R9, R17, R19, R20 (a), R21, R22
   3  even subgraphs of a simple bipartite graph    R9 (|Π| ≥ 4), R14 (a)
   4  two occupied slices                           R10, R11, R12, R13
   5  the anchored root                             R8 (`cyclic_anchor`)
   6  decompositions into parts                     R14 (b), R16, R18, R20 (b)
   7  walks                                         R23, R24 (b), (c)
   8  even edge sets, circuits, Veblen              R14 (a), R15 (circuit = simple cycle)
   9  link with the shared `Sector`                 R3, R4, R7, R16
  10  echelon membership test                       R5
  11  symmetries from row permutations              R8
  12  anchor + minimality                           R8 + R10 (case A of section 5)
  13  lifted grid → slice coordinates               R2 (given R1), R8
  14  R16 assembled
  15  anchor + decomposition + minimality           R14 (c) (case B of section 5)
  16  the lifted grid satisfies the hypotheses of 15
  17  uniqueness of the path of a circuit           R15 ("once")
  18  completeness of the two-slice skeleton        section 3, case A (abstract model)
  19  the chain of cycles                           R16 iterated (section 3, case B)

What is not here: anything about the C++ loops themselves (DFS enumeration R15, BFS table
R23, the fixpoint loop `calc` R24 (a), the echelon loops R5, the bit masks R19) and the
completeness of the ≥ 3-slice search as a whole (sections 14, 15 and 19 give its starting
configuration and the chain of cycles to follow; R17–R24 say that no prune cuts that chain;
the assembly into one theorem about a model of `Cycles::sub` is not done).

Rules already in the shared library (used, not repeated):
  C1-R6  `Sector.IsMinLogical.eq_zero_or_eq_of_supp_subset`   (Minimality.lean)
  C1-R7  `Sector.IsMinLogical.two_mul_inter_le`               (Minimality.lean)
  C1-R8  `Sector.IsCostMin.permute`, `Sector.IsAut`           (Symmetry.lean)
  C1-R13 `exists_first_candidate`                             (Cuts.lean)
  C1-R4  `even_wt_of_ones_check`, `Sector.Excluded.succ_of_even` (Cuts.lean)
-/
import QEDVerify

namespace QEDVerify.Code01

open Finset

/-! ## 1. Fibre parities

`fib f E y` is the number of elements of `E` over `y`; a check "row `y`" is the fibre of
`f` over `y`, and `E` satisfies all these checks iff `FibEven f E`. -/

section Fibre

variable {α β : Type*} [DecidableEq β]

/-- `fib f E y`: the number of elements of `E` that `f` maps to `y`. -/
def fib (f : α → β) (E : Finset α) (y : β) : ℕ := (E.filter fun e => f e = y).card

/-- All fibres of `f` on `E` are even: `E` satisfies every check of the family `f`. -/
def FibEven (f : α → β) (E : Finset α) : Prop := ∀ y, Even (fib f E y)

/-- The points whose fibre is odd: the violated checks of the family `f`. -/
def oddFib (f : α → β) (E : Finset α) : Finset β :=
  (E.image f).filter fun y => Odd (fib f E y)

theorem fib_pos_iff {f : α → β} {E : Finset α} {y : β} :
    0 < fib f E y ↔ ∃ e ∈ E, f e = y := by
  unfold fib
  rw [Finset.card_pos]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  · rintro ⟨e, he, hy⟩
    exact ⟨e, Finset.mem_filter.2 ⟨he, hy⟩⟩

theorem mem_oddFib {f : α → β} {E : Finset α} {y : β} :
    y ∈ oddFib f E ↔ Odd (fib f E y) := by
  unfold oddFib
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨e, he, hy⟩ := fib_pos_iff.1 h.pos
    exact ⟨⟨e, he, hy⟩, h⟩

theorem oddFib_subset_image (f : α → β) (E : Finset α) : oddFib f E ⊆ E.image f :=
  Finset.filter_subset _ _

/-- There are at most `|E|` odd fibres. -/
theorem card_oddFib_le (f : α → β) (E : Finset α) : (oddFib f E).card ≤ E.card :=
  (Finset.card_le_card (oddFib_subset_image f E)).trans Finset.card_image_le

theorem card_eq_sum_fib (f : α → β) (E : Finset α) :
    E.card = ∑ y ∈ E.image f, fib f E y :=
  Finset.card_eq_sum_card_image f E

/-- A set all of whose fibres are even has even cardinality.
(C1-R4 with `f = Prod.snd`; "every cycle of a bipartite graph is even" with `f` = the
U-endpoint, C1-R14 (a).) -/
theorem even_card_of_fibEven {f : α → β} {E : Finset α} (h : FibEven f E) : Even E.card := by
  rw [card_eq_sum_fib f E]
  exact Finset.even_sum _ (fun y _ => h y)

/-- If the fibre through `e` is even, it contains a second element. -/
theorem exists_ne_of_even_fib {f : α → β} {E : Finset α} {e : α} (he : e ∈ E)
    (h : Even (fib f E (f e))) : ∃ e' ∈ E, e' ≠ e ∧ f e' = f e := by
  have h1 : 0 < fib f E (f e) := fib_pos_iff.2 ⟨e, he, rfl⟩
  have h2 : 1 < fib f E (f e) := by
    rcases h with ⟨k, hk⟩
    omega
  unfold fib at h2
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.1 h2
  have hm₁ := Finset.mem_filter.1 he₁
  have hm₂ := Finset.mem_filter.1 he₂
  by_cases h₁ : e₁ = e
  · exact ⟨e₂, hm₂.1, fun h₂ => hne (h₁.trans h₂.symm), hm₂.2⟩
  · exact ⟨e₁, hm₁.1, h₁, hm₁.2⟩

/-- Odd fibres cost one element each, and every further nonempty even fibre costs two:
`|odd fibres| + 2 |F| ≤ |R|` for any set `F` of points with a nonempty even fibre.
(The counting behind C1-R21.) -/
theorem card_oddFib_add_two_mul_le {f : α → β} {R : Finset α} {F : Finset β}
    (hF : ∀ y ∈ F, Even (fib f R y) ∧ 0 < fib f R y) :
    (oddFib f R).card + 2 * F.card ≤ R.card := by
  have hdisj : Disjoint (oddFib f R) F := by
    rw [Finset.disjoint_left]
    intro y hy hyF
    exact (Nat.not_even_iff_odd.2 (mem_oddFib.1 hy)) (hF y hyF).1
  have hsub : oddFib f R ∪ F ⊆ R.image f := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact oddFib_subset_image f R h
    · obtain ⟨e, he, hfe⟩ := fib_pos_iff.1 (hF y h).2
      exact Finset.mem_image.2 ⟨e, he, hfe⟩
  have h1 : (oddFib f R).card ≤ ∑ y ∈ oddFib f R, fib f R y := by
    have := Finset.card_nsmul_le_sum (oddFib f R) (fun y => fib f R y) 1
      (fun y hy => by have := (mem_oddFib.1 hy).pos; omega)
    simpa using this
  have h2 : F.card * 2 ≤ ∑ y ∈ F, fib f R y := by
    have := Finset.card_nsmul_le_sum F (fun y => fib f R y) 2 (fun y hy => by
      rcases (hF y hy).1 with ⟨k, hk⟩
      have := (hF y hy).2
      omega)
    simpa using this
  have h3 : ∑ y ∈ oddFib f R ∪ F, fib f R y ≤ ∑ y ∈ R.image f, fib f R y :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_union hdisj, ← card_eq_sum_fib] at h3
  omega

variable [DecidableEq α]

theorem fib_union_of_disjoint {f : α → β} {E₁ E₂ : Finset α} (h : Disjoint E₁ E₂) (y : β) :
    fib f (E₁ ∪ E₂) y = fib f E₁ y + fib f E₂ y := by
  unfold fib
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem fib_eq_add_sdiff {f : α → β} {T S : Finset α} (h : T ⊆ S) (y : β) :
    fib f S y = fib f T y + fib f (S \ T) y := by
  rw [← fib_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

theorem FibEven.union {f : α → β} {E₁ E₂ : Finset α} (h₁ : FibEven f E₁) (h₂ : FibEven f E₂)
    (h : Disjoint E₁ E₂) : FibEven f (E₁ ∪ E₂) := by
  intro y
  rw [fib_union_of_disjoint h]
  exact (h₁ y).add (h₂ y)

theorem FibEven.sdiff {f : α → β} {T S : Finset α} (hS : FibEven f S) (hT : FibEven f T)
    (h : T ⊆ S) : FibEven f (S \ T) := by
  intro y
  have h2 := hS y
  rw [fib_eq_add_sdiff h y, Nat.even_add] at h2
  exact h2.1 (hT y)

/-- If `S` satisfies all checks and `T ⊆ S`, the residual `S \ T` violates exactly the
checks that `T` violates. -/
theorem odd_fib_sdiff_iff {f : α → β} {T S : Finset α} (hS : FibEven f S) (h : T ⊆ S)
    (y : β) : Odd (fib f (S \ T) y) ↔ Odd (fib f T y) := by
  have h2 := hS y
  rw [fib_eq_add_sdiff h y, Nat.even_add] at h2
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, h2]

theorem oddFib_sdiff {f : α → β} {T S : Finset α} (hS : FibEven f S) (h : T ⊆ S) :
    oddFib f (S \ T) = oddFib f T := by
  ext y
  rw [mem_oddFib, mem_oddFib, odd_fib_sdiff_iff hS h]

/-- **Every violated check needs a future element** (C1-R11 for a vertex class, C1-R17 for
the position rows).  If `S` satisfies all checks of the family `f` and `T ⊆ S`, the number
of checks violated by `T` is at most `|S \ T|`. -/
theorem card_oddFib_le_card_sdiff {f : α → β} {T S : Finset α} (hS : FibEven f S)
    (h : T ⊆ S) : (oddFib f T).card ≤ (S \ T).card := by
  rw [← oddFib_sdiff hS h]
  exact card_oddFib_le f _

theorem card_oddFib_add_card_le {f : α → β} {T S : Finset α} (hS : FibEven f S)
    (h : T ⊆ S) : (oddFib f T).card + T.card ≤ S.card := by
  have h1 := card_oddFib_le_card_sdiff hS h
  have h2 := Finset.card_sdiff_add_card_eq_card h
  omega

/-- A violated check of `T` is repaired by some element of `S \ T` (C1-R13, C1-R16). -/
theorem exists_of_mem_oddFib {f : α → β} {T S : Finset α} (hS : FibEven f S) (h : T ⊆ S)
    {y : β} (hy : y ∈ oddFib f T) : ∃ e ∈ S, e ∉ T ∧ f e = y := by
  rw [← oddFib_sdiff hS h] at hy
  obtain ⟨e, he, hfe⟩ := Finset.mem_image.1 (oddFib_subset_image f _ hy)
  exact ⟨e, (Finset.mem_sdiff.1 he).1, (Finset.mem_sdiff.1 he).2, hfe⟩

/-- **Tight case** (C1-R12).  If the number of violated checks equals the number of
elements still to come, every remaining element lies on a violated check. -/
theorem mem_oddFib_of_tight {f : α → β} {T S : Finset α} (hS : FibEven f S) (h : T ⊆ S)
    (htight : (S \ T).card ≤ (oddFib f T).card) {e : α} (he : e ∈ S \ T) :
    f e ∈ oddFib f T := by
  rw [← oddFib_sdiff hS h] at htight ⊢
  have h1 : oddFib f (S \ T) ⊆ (S \ T).image f := oddFib_subset_image f _
  have h2 : ((S \ T).image f).card ≤ (oddFib f (S \ T)).card :=
    Finset.card_image_le.trans htight
  rw [Finset.eq_of_subset_of_card_le h1 h2]
  exact Finset.mem_image_of_mem f he

end Fibre

/-! ## 2. Slices and positions: counting rules for partial supports -/

section Slices

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Condition (P) of C1-R3: every position is used by an even number of slices. -/
abbrev PosEven (S : Finset (A × P)) : Prop := FibEven Prod.snd S

/-- `O(T)`: the odd ("unpaired") positions of a partial support (`ul[0..nu)` in
`fast.cpp`). -/
abbrev oddPos (T : Finset (A × P)) : Finset P := oddFib Prod.snd T

/-- `S_a`: the positions used in slice `a`. -/
def slice (S : Finset (A × P)) (a : A) : Finset P :=
  (S.filter fun e => e.1 = a).image Prod.snd

theorem mem_slice {S : Finset (A × P)} {a : A} {p : P} : p ∈ slice S a ↔ (a, p) ∈ S := by
  unfold slice
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a', p'⟩, he, hp⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    have h2' : a' = a := h2
    have hp' : p' = p := hp
    subst h2' hp'
    exact h1
  · intro h
    exact ⟨(a, p), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

theorem card_slice (S : Finset (A × P)) (a : A) :
    (slice S a).card = (S.filter fun e => e.1 = a).card := by
  unfold slice
  apply Finset.card_image_of_injOn
  intro e₁ h₁ e₂ h₂ h
  have h₁' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2
  have h₂' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2
  exact Prod.ext (h₁'.trans h₂'.symm) h

omit [DecidableEq A] in
/-- Every qubit of a (P)-even support has a partner at the same position in another
slice. -/
theorem exists_partner {S : Finset (A × P)} (hS : PosEven S) {a : A} {p : P}
    (h : (a, p) ∈ S) : ∃ a', a' ≠ a ∧ (a', p) ∈ S := by
  obtain ⟨⟨a', p'⟩, he', hne, hp⟩ := exists_ne_of_even_fib (f := Prod.snd) h (hS p)
  have hp' : p' = p := hp
  subst hp'
  exact ⟨a', fun h1 => hne (by rw [h1]), he'⟩

omit [DecidableEq A] in
/-- **C1-R9, first part.**  A nonempty support satisfying the position checks occupies at
least two slices (and it does so at one common position).  Only condition (P) is used. -/
theorem exists_two_slices {S : Finset (A × P)} (hS : PosEven S) (hne : S.Nonempty) :
    ∃ a a' p, a ≠ a' ∧ (a, p) ∈ S ∧ (a', p) ∈ S := by
  obtain ⟨⟨a, p⟩, h⟩ := hne
  obtain ⟨a', hne', h'⟩ := exists_partner hS h
  exact ⟨a, a', p, hne'.symm, h, h'⟩

omit [DecidableEq A] in
/-- **C1-R9, second part.**  If a (P)-even support lies in the two slices `a`, `b`, it uses
the same positions in both. -/
theorem mem_iff_of_two_slices {S : Finset (A × P)} (hS : PosEven S) {a b : A}
    (hocc : ∀ e ∈ S, e.1 = a ∨ e.1 = b) (p : P) : (a, p) ∈ S ↔ (b, p) ∈ S := by
  constructor
  · intro h
    obtain ⟨a', hne, h'⟩ := exists_partner hS h
    rcases hocc _ h' with h1 | h1
    · exact absurd h1 hne
    · have h2 : a' = b := h1
      rw [← h2]; exact h'
  · intro h
    obtain ⟨a', hne, h'⟩ := exists_partner hS h
    rcases hocc _ h' with h1 | h1
    · have h2 : a' = a := h1
      rw [← h2]; exact h'
    · exact absurd h1 hne

/-- **C1-R9, second part (cardinalities).**  With exactly the two slices `a ≠ b` occupied,
`S_a = S_b` and `|S| = 2 |S_a|`.  This is why `DoubleLayer` (`fast.cpp:95–147`) searches
position sets of size at most `W/2`. -/
theorem card_eq_two_mul_of_two_slices {S : Finset (A × P)} (hS : PosEven S) {a b : A}
    (hab : a ≠ b) (hocc : ∀ e ∈ S, e.1 = a ∨ e.1 = b) :
    slice S a = slice S b ∧ S.card = 2 * (slice S a).card := by
  have hsl : slice S a = slice S b := by
    ext p; rw [mem_slice, mem_slice, mem_iff_of_two_slices hS hocc]
  refine ⟨hsl, ?_⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun e => e.1 = a)
  have h2 : (S.filter fun e => ¬ e.1 = a) = S.filter fun e => e.1 = b := by
    apply Finset.filter_congr
    intro e he
    constructor
    · intro h
      rcases hocc e he with h' | h'
      · exact absurd h' h
      · exact h'
    · intro h h'
      exact hab (h'.symm.trans h)
  rw [h2, ← card_slice, ← card_slice, ← hsl] at h1
  omega

/-- **C1-R22.**  No slice holds more than half of a (P)-even support
(`hi = min(W/2, …)` at `fast.cpp:277`).  Only condition (P) is used. -/
theorem two_mul_card_slice_le {S : Finset (A × P)} (hS : PosEven S) (a : A) :
    2 * (slice S a).card ≤ S.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun e => e.1 = a)
  have h2 : slice S a ⊆ (S.filter fun e => ¬ e.1 = a).image Prod.snd := by
    intro p hp
    obtain ⟨a', hne, h'⟩ := exists_partner hS (mem_slice.1 hp)
    exact Finset.mem_image.2 ⟨(a', p), Finset.mem_filter.2 ⟨h', hne⟩, rfl⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_image_le
  rw [← card_slice] at h1
  omega

/-- C1-R22, as used: a set `C ⊆ S` inside one slice has at most `|S|/2 ≤ W/2` elements. -/
theorem card_le_half_of_one_slice {S C : Finset (A × P)} (hS : PosEven S) (hC : C ⊆ S)
    {a : A} (ha : ∀ e ∈ C, e.1 = a) {W : ℕ} (hW : S.card ≤ W) : C.card ≤ W / 2 := by
  have h1 : C ⊆ S.filter fun e => e.1 = a := fun e he =>
    Finset.mem_filter.2 ⟨hC he, ha e he⟩
  have h2 := Finset.card_le_card h1
  rw [← card_slice] at h2
  have h3 := two_mul_card_slice_le hS a
  omega

/-- **C1-R17.**  Every odd position needs a future edge: `|O(T)| ≤ |S \ T|` whenever
`T ⊆ S` and `S` satisfies the position checks (`if(nu>rem)return;`, `fast.cpp:243`). -/
theorem card_oddPos_le_residual {S T : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S) :
    (oddPos T).card ≤ (S \ T).card :=
  card_oddFib_le_card_sdiff hS hT

/-- C1-R17 with the cutoff: `nu ≤ rem = W - |T|`. -/
theorem card_oddPos_le_rem {S T : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S) {W : ℕ}
    (hW : S.card ≤ W) : (oddPos T).card ≤ W - T.card := by
  have h : (oddPos T).card + T.card ≤ S.card := card_oddFib_add_card_le hS hT
  omega

/-- An odd position of `T` carries an edge of `S \ T` (first claim of C1-R16). -/
theorem exists_residual_edge {S T : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S) {p : P}
    (hp : p ∈ oddPos T) : ∃ a, (a, p) ∈ S ∧ (a, p) ∉ T := by
  obtain ⟨⟨a, q⟩, he, hne, hfe⟩ := exists_of_mem_oddFib hS hT hp
  have hq : q = p := hfe
  subst hq
  exact ⟨a, he, hne⟩

/-- **C1-R21, general form.**  Let `T ⊆ S`, `S` (P)-even, and let `F` be a set of positions
that are even in `T` and carry an edge of `S \ T`.  Then `|O(T)| + 2 |F| ≤ |S \ T|`:
each odd position costs one future edge and each fresh position costs two. -/
theorem card_oddPos_add_two_mul_fresh_le {S T : Finset (A × P)} (hS : PosEven S)
    (hT : T ⊆ S) {F : Finset P}
    (hF : ∀ p ∈ F, p ∉ oddPos T ∧ ∃ a, (a, p) ∈ S ∧ (a, p) ∉ T) :
    (oddPos T).card + 2 * F.card ≤ (S \ T).card := by
  have hF' : ∀ y ∈ F, Even (fib Prod.snd (S \ T) y) ∧ 0 < fib Prod.snd (S \ T) y := by
    intro y hy
    obtain ⟨hodd, a, h1, h2⟩ := hF y hy
    constructor
    · have h3 : ¬ Odd (fib Prod.snd (S \ T) y) := by
        rw [odd_fib_sdiff_iff hS hT]
        exact fun h => hodd (mem_oddFib.2 h)
      exact Nat.not_odd_iff_even.1 h3
    · exact fib_pos_iff.2 ⟨(a, y), Finset.mem_sdiff.2 ⟨h1, h2⟩, rfl⟩
  have h1 := card_oddFib_add_two_mul_le hF'
  rw [oddFib_sdiff hS hT] at h1
  exact h1

/-- **C1-R21 (fresh-edge budget), as used at `fast.cpp:277`.**  `T` the edges chosen so
far, `C` the next cycle: disjoint from `T`, `T ∪ C ⊆ S`, and with pairwise distinct
positions (true for a set inside one slice).  The number `f` of edges of `C` at positions
that are even in `T` ("fresh" edges) satisfies `|O(T)| + 2 f + |T| ≤ |S|`, i.e.
`f ≤ (rem - nu) / 2` with `rem = W - |T|`, `nu = |O(T)|`.  Only condition (P) of `S` is
used. -/
theorem fresh_budget {S T C : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S) (hC : C ⊆ S)
    (hTC : Disjoint T C) (hinj : Set.InjOn Prod.snd (C : Set (A × P))) :
    (oddPos T).card + 2 * (C.filter fun e => e.2 ∉ oddPos T).card + T.card ≤ S.card := by
  obtain ⟨F, hFdef⟩ : ∃ F, F = (C.filter fun e => e.2 ∉ oddPos T).image Prod.snd := ⟨_, rfl⟩
  have hFcard : F.card = (C.filter fun e => e.2 ∉ oddPos T).card := by
    rw [hFdef]
    apply Finset.card_image_of_injOn
    intro e₁ h₁ e₂ h₂ h
    exact hinj (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).1) h
  have hF : ∀ p ∈ F, p ∉ oddPos T ∧ ∃ a, (a, p) ∈ S ∧ (a, p) ∉ T := by
    intro p hp
    rw [hFdef] at hp
    obtain ⟨⟨a, q⟩, he, hq⟩ := Finset.mem_image.1 hp
    have hq' : q = p := hq
    subst hq'
    obtain ⟨heC, hodd⟩ := Finset.mem_filter.1 he
    exact ⟨hodd, a, hC heC, Finset.disjoint_right.1 hTC heC⟩
  have h1 := card_oddPos_add_two_mul_fresh_le hS hT hF
  have h2 := Finset.card_sdiff_add_card_eq_card hT
  rw [hFcard] at h1
  omega

/-- C1-R21 in the program's variables: `2 f ≤ rem - nu`. -/
theorem fresh_budget_rem {S T C : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S)
    (hC : C ⊆ S) (hTC : Disjoint T C) (hinj : Set.InjOn Prod.snd (C : Set (A × P)))
    {W : ℕ} (hW : S.card ≤ W) :
    2 * (C.filter fun e => e.2 ∉ oddPos T).card ≤ (W - T.card) - (oddPos T).card := by
  have h := fresh_budget hS hT hC hTC hinj
  omega

omit [DecidableEq A] [DecidableEq P] in
/-- A set of edges inside one slice has pairwise distinct positions (the hypothesis `hinj`
of `fresh_budget` for a cycle of one slice graph). -/
theorem injOn_snd_of_one_slice {C : Finset (A × P)} {a : A} (ha : ∀ e ∈ C, e.1 = a) :
    Set.InjOn Prod.snd (C : Set (A × P)) := by
  intro e₁ h₁ e₂ h₂ h
  exact Prod.ext ((ha e₁ (Finset.mem_coe.1 h₁)).trans (ha e₂ (Finset.mem_coe.1 h₂)).symm) h

/-- **C1-R20 (a).**  If the residual `S \ T` lies in one slice `a`, it consists exactly of
the edges `(a, p)` with `p` an odd position of `T`.  So the one-slice test at
`fast.cpp:262–271`, which adds `(a, p)` for every `p ∈ O(T)`, reconstructs `S`.
Only `T ⊆ S` and condition (P) of `S` are used. -/
theorem one_slice_residual {S T : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S) {a : A}
    (hone : ∀ e ∈ S \ T, e.1 = a) : S \ T = (oddPos T).image fun p => (a, p) := by
  ext ⟨a', p⟩
  rw [Finset.mem_image]
  constructor
  · intro h
    have ha : a' = a := hone _ h
    subst ha
    refine ⟨p, ?_, rfl⟩
    have hcard : fib Prod.snd (S \ T) p = 1 := by
      unfold fib
      rw [Finset.card_eq_one]
      refine ⟨(a', p), ?_⟩
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hp⟩
        exact Prod.ext (hone e he) hp
      · rintro rfl
        exact ⟨h, rfl⟩
    have hodd : Odd (fib Prod.snd (S \ T) p) := by rw [hcard]; exact odd_one
    rw [odd_fib_sdiff_iff hS hT] at hodd
    exact mem_oddFib.2 hodd
  · rintro ⟨q, hq, hqe⟩
    obtain ⟨e, heS, heT, hfe⟩ := exists_of_mem_oddFib hS hT hq
    have he : e ∈ S \ T := Finset.mem_sdiff.2 ⟨heS, heT⟩
    have h1 : e = (a', p) := by
      rw [← hqe]; exact Prod.ext (hone e he) hfe
    rw [← h1]; exact he

/-- C1-R20 (a), consequences: `S = T ∪ {(a,p) : p ∈ O(T)}`, none of the added edges is in
`T`, and `nu = |S \ T|`. -/
theorem one_slice_residual' {S T : Finset (A × P)} (hS : PosEven S) (hT : T ⊆ S) {a : A}
    (hone : ∀ e ∈ S \ T, e.1 = a) :
    S = T ∪ ((oddPos T).image fun p => (a, p)) ∧ (∀ p ∈ oddPos T, (a, p) ∉ T) ∧
      (oddPos T).card = (S \ T).card := by
  have h := one_slice_residual hS hT hone
  refine ⟨?_, ?_, ?_⟩
  · rw [← h, Finset.union_sdiff_of_subset hT]
  · intro p hp hpT
    have : (a, p) ∈ S \ T := by rw [h]; exact Finset.mem_image.2 ⟨p, hp, rfl⟩
    exact (Finset.mem_sdiff.1 this).2 hpT
  · rw [h]
    exact (Finset.card_image_of_injOn (fun p _ p' _ hpp => congrArg Prod.snd hpp)).symm

/-! ### Slice graphs -/

variable {U : Type*} [DecidableEq U]

/-- The vertex at the `u`-end of the edge `e = (a, p)` of the slice graph `G_a`, tagged
with its slice.  The fibres of `vtx u` are the vertex rows of C1-R2 (3). -/
def vtx (u : A → P → U) (e : A × P) : A × U := (e.1, u e.1 e.2)

/-- The degree of the vertex `x` of `G_a` in `S_a` is the fibre of `vtx u` over `(a, x)`. -/
theorem fib_slice (u : A → P → U) (S : Finset (A × P)) (a : A) (x : U) :
    fib (u a) (slice S a) x = fib (vtx u) S (a, x) := by
  unfold fib
  have h : (slice S a).filter (fun p => u a p = x) =
      (S.filter fun e => vtx u e = (a, x)).image Prod.snd := by
    ext p
    rw [Finset.mem_filter, mem_slice, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(a, p), Finset.mem_filter.2 ⟨h1, ?_⟩, rfl⟩
      show (a, u a p) = (a, x)
      rw [h2]
    · rintro ⟨⟨a', q⟩, he, hq⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      have ha : a' = a := congrArg Prod.fst h2
      have hq' : q = p := hq
      subst ha hq'
      exact ⟨h1, congrArg Prod.snd h2⟩
  rw [h]
  apply Finset.card_image_of_injOn
  intro e₁ h₁ e₂ h₂ h'
  have a₁ : e₁.1 = a := congrArg Prod.fst (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2
  have a₂ : e₂.1 = a := congrArg Prod.fst (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2
  exact Prod.ext (a₁.trans a₂.symm) h'

/-- If all vertex rows of the family `u` are satisfied by `S`, every vertex of `G_a` has
even degree in `S_a`. -/
theorem fibEven_slice {u : A → P → U} {S : Finset (A × P)} (h : FibEven (vtx u) S) (a : A) :
    FibEven (u a) (slice S a) := fun x => by
  rw [fib_slice]; exact h (a, x)

/-- `p ∈ O(T)` is *isolated* on the `u`-side (C1-R19): no other odd position `q` shares a
`u`-vertex with `p` in a slice where both are unused.  (`!u` after the loop at
`fast.cpp:252–256`; `both & maskU[p][…]` tests exactly "unused in slice `a` for both, and
same `u`-vertex in slice `a`".) -/
def IsIsolated (u : A → P → U) (T : Finset (A × P)) (p : P) : Prop :=
  ∀ q ∈ oddPos T, q ≠ p → ∀ a, (a, p) ∉ T → (a, q) ∉ T → u a p ≠ u a q

/-- **C1-R19, minimal hypotheses.**  Let `R` be a set of edges disjoint from `T` such that
every odd position of `T` carries an edge of `R` and every `u`-vertex has even degree in
`R` (for the program: `R = S \ T`).  If every `p ∈ I` is an isolated odd position, then
`|O(T)| + |I| ≤ |R|`: the isolated positions need pairwise distinct extra edges, none of
which sits at an odd position. -/
theorem card_oddPos_add_card_isolated_le_of_residual (u : A → P → U)
    {T R : Finset (A × P)} (hdisj : Disjoint T R) (hodd : ∀ p ∈ oddPos T, ∃ a, (a, p) ∈ R)
    (hdeg : FibEven (vtx u) R) {I : Finset P}
    (hI : ∀ p ∈ I, p ∈ oddPos T ∧ IsIsolated u T p) :
    (oddPos T).card + I.card ≤ R.card := by
  classical
  rcases (oddPos T).eq_empty_or_nonempty with hempty | ⟨p₀, hp₀⟩
  · have hIe : I = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      have := (hI p hp).1
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty p)
    rw [hempty, hIe]
    simp
  obtain ⟨a₀, _⟩ := hodd p₀ hp₀
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty P := ⟨p₀⟩
  choose! af haf using hodd
  have hsecond : ∀ p ∈ I, ∃ q, q ≠ p ∧ (af p, q) ∈ R ∧ u (af p) q = u (af p) p := by
    intro p hp
    have hpR := haf p (hI p hp).1
    obtain ⟨⟨a', q⟩, he', hne, hv⟩ := exists_ne_of_even_fib (f := vtx u) hpR (hdeg _)
    have h1 : a' = af p := congrArg Prod.fst hv
    have h2 : u a' q = u (af p) p := congrArg Prod.snd hv
    subst h1
    exact ⟨q, fun h => hne (by rw [h]), he', h2⟩
  choose! gq hg1 hg2 hg3 using hsecond
  have hnotT : ∀ {e}, e ∈ R → e ∉ T := fun he hT => Finset.disjoint_left.1 hdisj hT he
  have hgodd : ∀ p ∈ I, gq p ∉ oddPos T := by
    intro p hp hq
    exact (hI p hp).2 (gq p) hq (hg1 p hp) (af p) (hnotT (haf p (hI p hp).1))
      (hnotT (hg2 p hp)) (hg3 p hp).symm
  have hginj : Set.InjOn (fun p => (af p, gq p)) (I : Set P) := by
    intro p hp p' hp' h
    by_contra hne
    have hpI := Finset.mem_coe.1 hp
    have hpI' := Finset.mem_coe.1 hp'
    have ha : af p = af p' := congrArg Prod.fst h
    have hq : gq p = gq p' := congrArg Prod.snd h
    have h1 : u (af p) p = u (af p) p' := by
      rw [← hg3 p hpI, hq, ha]
      exact hg3 p' hpI'
    refine (hI p hpI).2 p' (hI p' hpI').1 (Ne.symm hne) (af p)
      (hnotT (haf p (hI p hpI).1)) ?_ h1
    rw [ha]
    exact hnotT (haf p' (hI p' hpI').1)
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = (oddPos T).image fun p => (af p, p) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = I.image fun p => (af p, gq p) := ⟨_, rfl⟩
  have hc₁ : E₁.card = (oddPos T).card := by
    rw [hE₁]
    exact Finset.card_image_of_injOn (fun p _ p' _ h => congrArg Prod.snd h)
  have hc₂ : E₂.card = I.card := by
    rw [hE₂]
    exact Finset.card_image_of_injOn hginj
  have hd : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left, hE₁, hE₂]
    intro e h₁ h₂
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨p', hp', h⟩ := Finset.mem_image.1 h₂
    have h3 : gq p' = p := congrArg Prod.snd h
    apply hgodd p' hp'
    rw [h3]
    exact hp
  have hsub : E₁ ∪ E₂ ⊆ R := by
    rw [hE₁, hE₂]
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact haf p hp
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact hg2 p hp
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hc₁, hc₂] at h
  exact h

/-- **C1-R19 (isolated mandatory endpoints), as stated by the reviewer.**  `T ⊆ S`, `S`
(P)-even, and `S`, `T` both even at every `u`-vertex.  The number of isolated odd
positions is at most `|S \ T| - |O(T)|` (`lostU > extra` at `fast.cpp:258`; the same
theorem with `v` in place of `u` gives the bound for `lostV`). -/
theorem card_oddPos_add_card_isolated_le (u : A → P → U) {S T : Finset (A × P)}
    (hT : T ⊆ S) (hS : PosEven S) (hSu : FibEven (vtx u) S) (hTu : FibEven (vtx u) T)
    {I : Finset P} (hI : ∀ p ∈ I, p ∈ oddPos T ∧ IsIsolated u T p) :
    (oddPos T).card + I.card ≤ (S \ T).card :=
  card_oddPos_add_card_isolated_le_of_residual u Finset.disjoint_sdiff
    (fun p hp => by
      obtain ⟨a, h1, h2⟩ := exists_residual_edge hS hT hp
      exact ⟨a, Finset.mem_sdiff.2 ⟨h1, h2⟩⟩)
    (hSu.sdiff hTu hT) hI

/-- C1-R19 in the program's variables: `lost ≤ extra = rem - nu`. -/
theorem card_isolated_le_extra (u : A → P → U) {S T : Finset (A × P)}
    (hT : T ⊆ S) (hS : PosEven S) (hSu : FibEven (vtx u) S) (hTu : FibEven (vtx u) T)
    {I : Finset P} (hI : ∀ p ∈ I, p ∈ oddPos T ∧ IsIsolated u T p) {W : ℕ}
    (hW : S.card ≤ W) : I.card ≤ (W - T.card) - (oddPos T).card := by
  have h1 := card_oddPos_add_card_isolated_le u hT hS hSu hTu hI
  have h2 := Finset.card_sdiff_add_card_eq_card hT
  omega

end Slices

/-! ## 3. Even subgraphs of a simple bipartite graph

A bipartite graph is given by its edge type `P` and the two endpoint maps `eu : P → U`,
`ev : P → V`; it is simple iff `p ↦ (eu p, ev p)` is injective (C1-R2 (4)). -/

section Bipartite

variable {P U V : Type*} [DecidableEq P] [DecidableEq U] [DecidableEq V]

/-- **C1-R9 (last claim) / C1-R14 (a), length ≥ 4.**  A nonempty edge set of a simple
bipartite graph in which every vertex has even degree has at least four edges. -/
theorem four_le_card_of_even (eu : P → U) (ev : P → V)
    (hsimple : ∀ p q, eu p = eu q → ev p = ev q → p = q) {E : Finset P}
    (hu : FibEven eu E) (hv : FibEven ev E) (hne : E.Nonempty) : 4 ≤ E.card := by
  obtain ⟨p₁, h₁⟩ := hne
  obtain ⟨p₂, h₂, h21, hu2⟩ := exists_ne_of_even_fib h₁ (hu _)
  obtain ⟨p₃, h₃, h31, hv3⟩ := exists_ne_of_even_fib h₁ (hv _)
  obtain ⟨p₄, h₄, h42, hv4⟩ := exists_ne_of_even_fib h₂ (hv _)
  have h32 : p₃ ≠ p₂ := fun h => h21 (hsimple _ _ hu2 (by rw [← h]; exact hv3))
  have h41 : p₄ ≠ p₁ := fun h => h21 (hsimple _ _ hu2 (by rw [← h]; exact hv4.symm))
  have h43 : p₄ ≠ p₃ := fun h =>
    h21 (hsimple _ _ hu2 (by rw [← hv3, ← h]; exact hv4.symm))
  have hsub : ({p₁, p₂, p₃, p₄} : Finset P) ⊆ E := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hn1 : p₁ ∉ ({p₂, p₃, p₄} : Finset P) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h21.symm, h31.symm, h41.symm⟩
  have hn2 : p₂ ∉ ({p₃, p₄} : Finset P) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h32.symm, h42.symm⟩
  have hcard : ({p₁, p₂, p₃, p₄} : Finset P).card = 4 := by
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_pair h43.symm]
  have := Finset.card_le_card hsub
  omega

end Bipartite

section TwoSliceSize

variable {A P U V : Type*} [DecidableEq A] [DecidableEq P] [DecidableEq U] [DecidableEq V]

/-- **C1-R9, last claim.**  If `S` satisfies the vertex rows of the slice graph `G_a`
(simple bipartite) and occupies slice `a`, then `|S_a| ≥ 4`.  With two occupied slices this
is `|Π| ≥ 4`, `|S| ≥ 8` (the guard `W >= 8` at `fast.cpp:292`). -/
theorem four_le_card_slice (u : A → P → U) (v : A → P → V) {S : Finset (A × P)} (a : A)
    (hsimple : ∀ p q, u a p = u a q → v a p = v a q → p = q)
    (hu : FibEven (vtx u) S) (hv : FibEven (vtx v) S) (hne : (slice S a).Nonempty) :
    4 ≤ (slice S a).card :=
  four_le_card_of_even (u a) (v a) hsimple (fibEven_slice hu a) (fibEven_slice hv a) hne

end TwoSliceSize

/-! ## 4. Two occupied slices (`DoubleLayer`, `fast.cpp:95–147`)

Here a position set `Γ` (the `Π` of the rule catalogue) stands for the support
`{(a,p), (b,p) : p ∈ Γ}` (C1-R9), `T ⊆ Γ` are the selected positions and `F` the forbidden
ones (`status = 1`, not selected).  Invariant I_A: `T ⊆ Γ` and `Disjoint F Γ`.
A *class* is one of the four maps `p ↦ u a p`, `v a p`, `u b p`, `v b p` (`checks[p][k]`);
`Γ` satisfies `FibEven c Γ` for each of them by `fibEven_slice` when the support is closed.
`un[k]` is `(oddFib c T).card`. -/

section Root

variable {P : Type*} [LinearOrder P]

/-- **C1-R10.**  Rooting at the least position `p₀ = min Γ`: the start state
`T = {p₀}`, `F = {p | p < p₀}` (`fast.cpp:143–144`) satisfies I_A. -/
theorem root_invariant {Γ : Finset P} (hne : Γ.Nonempty) :
    ({Γ.min' hne} : Finset P) ⊆ Γ ∧ ∀ p, p < Γ.min' hne → p ∉ Γ :=
  ⟨Finset.singleton_subset_iff.2 (Finset.min'_mem Γ hne),
    fun p hp hmem => absurd (Finset.min'_le Γ p hmem) (not_le.2 hp)⟩

end Root

section TwoSlices

variable {P X : Type*} [DecidableEq P] [DecidableEq X]

/-- **C1-R11 (count bound per vertex class).**  If `Γ` is even at every vertex of the class
`c`, `T ⊆ Γ` and `|Γ| ≤ |T| + rem`, then the number of odd vertices of the class is at most
`rem` (`if(maxodd>rem) return;`, `fast.cpp:116`). -/
theorem class_count_le (c : P → X) {Γ T : Finset P} (hΓ : FibEven c Γ) (hT : T ⊆ Γ)
    {rem : ℕ} (hrem : Γ.card ≤ T.card + rem) : (oddFib c T).card ≤ rem := by
  have h := card_oddFib_add_card_le hΓ hT
  omega

/-- **C1-R12 (tight class).**  If moreover `un = rem`, every remaining position of `Γ`
touches an odd vertex of that class (the filter at `fast.cpp:125, 129`). -/
theorem tight_class (c : P → X) {Γ T : Finset P} (hΓ : FibEven c Γ) (hT : T ⊆ Γ)
    {rem : ℕ} (hrem : Γ.card ≤ T.card + rem) (htight : rem ≤ (oddFib c T).card) {p : P}
    (hp : p ∈ Γ) (hpT : p ∉ T) : c p ∈ oddFib c T := by
  refine mem_oddFib_of_tight hΓ hT ?_ (Finset.mem_sdiff.2 ⟨hp, hpT⟩)
  have := Finset.card_sdiff_add_card_eq_card hT
  omega

/-- **C1-R11, abstract form (`unit_potential_bound` of the Lean targets).**  If adding one
element lowers a potential `φ` by at most one and `φ Γ = 0`, then `φ T ≤ |Γ \ T|` for every
`T ⊆ Γ`. -/
theorem unit_potential_bound (φ : Finset P → ℕ)
    (hstep : ∀ T e, e ∉ T → φ T ≤ φ (insert e T) + 1) {Γ : Finset P} (hΓ : φ Γ = 0) :
    ∀ T, T ⊆ Γ → φ T ≤ (Γ \ T).card := by
  intro T
  generalize hn : (Γ \ T).card = n
  induction n generalizing T with
  | zero =>
    intro hT
    have h1 : Γ ⊆ T := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    rw [Finset.Subset.antisymm hT h1, hΓ]
  | succ n ih =>
    intro hT
    have hpos : 0 < (Γ \ T).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    obtain ⟨heΓ, heT⟩ := Finset.mem_sdiff.1 he
    have h1 : Γ \ insert e T = (Γ \ T).erase e := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have h2 : (Γ \ insert e T).card = n := by
      rw [h1, Finset.card_erase_of_mem he, hn]
      omega
    have h3 := ih (insert e T) h2 (Finset.insert_subset heΓ hT)
    have h4 := hstep T e heT
    omega

/-- **C1-R12, abstract form.**  In the tight case `φ T = |Γ \ T|`, adding any remaining
element lowers the potential by exactly one. -/
theorem unit_potential_tight (φ : Finset P → ℕ)
    (hstep : ∀ T e, e ∉ T → φ T ≤ φ (insert e T) + 1) {Γ : Finset P} (hΓ : φ Γ = 0)
    {T : Finset P} (hT : T ⊆ Γ) (htight : (Γ \ T).card ≤ φ T) {e : P} (he : e ∈ Γ \ T) :
    φ (insert e T) + 1 = φ T := by
  obtain ⟨heΓ, heT⟩ := Finset.mem_sdiff.1 he
  have h1 : Γ \ insert e T = (Γ \ T).erase e := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  have h2 : (Γ \ insert e T).card + 1 = (Γ \ T).card := by
    rw [h1, Finset.card_erase_of_mem he]
    have := Finset.card_pos.2 ⟨e, he⟩
    omega
  have h3 := unit_potential_bound φ hstep hΓ (insert e T) (Finset.insert_subset heΓ hT)
  have h4 := hstep T e heT
  omega

/-- **C1-R13, existence of an option.**  Under I_A, every odd vertex `x` of a class `c` has
an incident position of `Γ` that is neither selected nor forbidden.  So an odd vertex
without options is a dead end (`if(!n)return;`, `fast.cpp:132`). -/
theorem exists_option (c : P → X) {Γ T F : Finset P} (hΓ : FibEven c Γ) (hT : T ⊆ Γ)
    (hF : Disjoint F Γ) {x : X} (hx : x ∈ oddFib c T) :
    ∃ p ∈ Γ, p ∉ T ∧ p ∉ F ∧ c p = x := by
  obtain ⟨p, hpΓ, hpT, hcp⟩ := exists_of_mem_oddFib hΓ hT hx
  exact ⟨p, hpΓ, hpT, fun h => Finset.disjoint_left.1 hF h hpΓ, hcp⟩

theorem indicator_ne_zero_iff [Fintype P] {s : Finset P} {q : P} :
    indicator s q ≠ 0 ↔ q ∈ s := by
  unfold indicator
  by_cases h : q ∈ s <;> simp [h]

/-- **C1-R13, first included option.**  Under I_A, if the option list meets `Γ`, then for
the first option `o` that lies in `Γ` the child state `(T ∪ {o}, F ∪ {earlier options})`
satisfies I_A again (`fast.cpp:137–139`: earlier siblings keep `status = 1`).  This is the
shared `exists_first_candidate` applied to the indicator of `Γ`. -/
theorem first_included_option [Fintype P] {Γ T F : Finset P} (hT : T ⊆ Γ)
    (hF : Disjoint F Γ) (opts : List P) (hopt : ∃ p ∈ opts, p ∈ Γ) :
    ∃ before o after, opts = before ++ o :: after ∧ o ∈ Γ ∧ insert o T ⊆ Γ ∧
      Disjoint (F ∪ before.toFinset) Γ := by
  obtain ⟨before, o, after, hsplit, ho, hbefore⟩ :=
    exists_first_candidate (indicator Γ) opts (by
      obtain ⟨p, hp, hpΓ⟩ := hopt
      exact ⟨p, hp, indicator_ne_zero_iff.2 hpΓ⟩)
  have hoΓ : o ∈ Γ := indicator_ne_zero_iff.1 ho
  refine ⟨before, o, after, hsplit, hoΓ, Finset.insert_subset hoΓ hT, ?_⟩
  rw [Finset.disjoint_union_left]
  refine ⟨hF, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx hxΓ
  exact indicator_ne_zero_iff.2 hxΓ (hbefore x (List.mem_toFinset.1 hx))

/-- **C1-R13, complete step of `DoubleLayer::rec`.**  `cs k` are the vertex classes, I_A
holds, `|Γ| ≤ |T| + rem`, and `x` is an odd vertex of class `k`.  Let `opts` be any list
that contains every position `p` incident to `x` with `status = 0` (`p ∉ T`, `p ∉ F`)
passing the tight filter of C1-R12, and no selected position.  Then some option `o` gives
a child `(T ∪ {o}, F ∪ {earlier options})` that satisfies I_A and has one more selected
position. -/
theorem exists_child [Fintype P] {ι : Type*} (cs : ι → P → X) {Γ T F : Finset P}
    (hΓ : ∀ k, FibEven (cs k) Γ) (hT : T ⊆ Γ) (hF : Disjoint F Γ) {rem : ℕ}
    (hrem : Γ.card ≤ T.card + rem) (k : ι) {x : X} (hx : x ∈ oddFib (cs k) T)
    (opts : List P) (hoptsT : ∀ p ∈ opts, p ∉ T)
    (hopts : ∀ p, p ∉ T → p ∉ F → cs k p = x →
      (∀ k', rem ≤ (oddFib (cs k') T).card → cs k' p ∈ oddFib (cs k') T) → p ∈ opts) :
    ∃ before o after, opts = before ++ o :: after ∧ o ∉ T ∧ insert o T ⊆ Γ ∧
      Disjoint (F ∪ before.toFinset) Γ := by
  obtain ⟨p, hpΓ, hpT, hpF, hcp⟩ := exists_option (cs k) (hΓ k) hT hF hx
  have hp : p ∈ opts := hopts p hpT hpF hcp
    (fun k' hk' => tight_class (cs k') (hΓ k') hT hrem hk' hpΓ hpT)
  obtain ⟨before, o, after, hsplit, _, h1, h2⟩ :=
    first_included_option hT hF opts ⟨p, hp, hpΓ⟩
  refine ⟨before, o, after, hsplit, hoptsT o ?_, h1, h2⟩
  rw [hsplit]
  simp

end TwoSlices

/-! ## 5. The anchored root (C1-R8) -/

section Anchor

variable {I : Type*} [LinearOrder I] {L : ℕ} [NeZero L]

/-- The order of positions: block first, then the fibre as a number in `[0, L)`.  For
`fast.cpp` a position is the integer `p = blk * L + t` (`blk = 8 b + c`), and the integer
order is this lexicographic order. -/
def posKey (x : I × ZMod L) : I ×ₗ ℕ := toLex (x.1, x.2.val)

/-- The fibre shift `σ^k` in position coordinates: `(blk, t) ↦ (blk, t + k)` (C1-R8). -/
def shiftPos (k : ZMod L) (x : I × ZMod L) : I × ZMod L := (x.1, x.2 + k)

/-- **C1-R8, `cyclic_anchor`.**  Let `s ∣ L` and let `Γ` be a nonempty set of positions.
Some shift by a multiple `j * s` moves `Γ` so that its least position has fibre `< s`.
Hence the roots `block * L + r`, `r < rootStep`, at `fast.cpp:299–302, 314–315` suffice,
provided the shift by `s` is a symmetry of the code (the hypothesis of the shared
`exists_lexMin_normalized`; checked for the stabilizer rows by `prep.py:50–51`). -/
theorem cyclic_anchor {s : ℕ} (hs : s ∣ L) (Γ : Finset (I × ZMod L)) (hne : Γ.Nonempty) :
    ∃ j : ℕ, ∃ m ∈ Γ.image (shiftPos ((j * s : ℕ) : ZMod L)),
      m.2.val < s ∧ ∀ x ∈ Γ.image (shiftPos ((j * s : ℕ) : ZMod L)), posKey m ≤ posKey x := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨c, hc⟩ := hs
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h, zero_mul] at hc; omega
    · exact h
  obtain ⟨m₀, hm₀, hmin₀⟩ := Γ.exists_min_image posKey hne
  have ht₀ : m₀.2.val < L := ZMod.val_lt m₀.2
  have hdm : s * (m₀.2.val / s) + m₀.2.val % s = m₀.2.val := Nat.div_add_mod _ _
  have hr : m₀.2.val % s < s := Nat.mod_lt _ hs0
  have hq : m₀.2.val / s ≤ c := by
    by_contra hcon
    have h1 : c + 1 ≤ m₀.2.val / s := by omega
    have h2 : s * (c + 1) ≤ s * (m₀.2.val / s) := Nat.mul_le_mul_left s h1
    rw [Nat.mul_add, ← hc] at h2
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨j, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ZMod L, k = ((j * s : ℕ) : ZMod L) := ⟨_, rfl⟩
  rw [← hk]
  have hval : (m₀.2 + k).val = m₀.2.val % s := by
    rw [ZMod.val_add, hk, ZMod.val_natCast, Nat.add_mod_mod]
    have h1 : m₀.2.val + j * s = m₀.2.val % s + L := by
      have h3 : L = s * (m₀.2.val / s) + s * j := by
        have h4 := hc
        rw [hj, Nat.mul_add] at h4
        exact h4
      have h2 : j * s = s * j := Nat.mul_comm _ _
      omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hr (Nat.le_of_dvd hL ⟨c, hc⟩))
  obtain ⟨m, hm, hmin⟩ := (Γ.image (shiftPos k)).exists_min_image posKey (hne.image _)
  refine ⟨m, hm, ?_, hmin⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
  have h1 : x.1 < m₀.1 ∨ x.1 = m₀.1 ∧ (x.2 + k).val ≤ (m₀.2 + k).val :=
    Prod.Lex.toLex_le_toLex.1 (hmin (shiftPos k m₀) (Finset.mem_image_of_mem _ hm₀))
  have h2 : m₀.1 < x.1 ∨ m₀.1 = x.1 ∧ m₀.2.val ≤ x.2.val :=
    Prod.Lex.toLex_le_toLex.1 (hmin₀ x hx)
  rw [hval] at h1
  show (x.2 + k).val < s
  rcases h1 with h1 | ⟨_, h1⟩
  · rcases h2 with h2 | ⟨h2, _⟩
    · exact absurd h1 (not_lt.2 h2.le)
    · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
  · exact lt_of_le_of_lt h1 hr

end Anchor

/-! ## 6. Decompositions into parts (C1-R14 (b), R16, R18, R20 (b))

`D` is a family of pairwise disjoint parts (the cycles of the decomposition), `D' ⊆ D` the
parts already placed; `S = D.biUnion id`, `T = D'.biUnion id` (invariant I_B). -/

section Decomposition

variable {α : Type*} [DecidableEq α]

/-- If every part has at least `k` elements, the union has at least `|D| * k`. -/
theorem card_mul_le_card_biUnion {D : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) {k : ℕ} (hk : ∀ C ∈ D, k ≤ C.card) :
    D.card * k ≤ (D.biUnion id).card := by
  rw [Finset.card_biUnion hdisj]
  have := Finset.card_nsmul_le_sum D (fun C => C.card) k hk
  simpa using this

/-- **C1-R14 (b), `min_part_le_third`.**  If a set of at most `W` elements is partitioned
into at least three parts, each of size `≥ k`, then `k ≤ W / 3`
(`k <= W/3` at `fast.cpp:315`). -/
theorem min_part_le_third {D : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (h3 : 3 ≤ D.card) {W : ℕ}
    (hW : (D.biUnion id).card ≤ W) {k : ℕ} (hk : ∀ C ∈ D, k ≤ C.card) : k ≤ W / 3 := by
  have h := card_mul_le_card_biUnion hdisj hk
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h' : 3 * k ≤ D.card * k := Nat.mul_le_mul_right k h3
  omega

/-- `min_part_le_third`, existence form: some part has at most `W / 3` elements. -/
theorem exists_part_le_third {D : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (h3 : 3 ≤ D.card) {W : ℕ}
    (hW : (D.biUnion id).card ≤ W) : ∃ C ∈ D, C.card ≤ W / 3 := by
  have hne : D.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨C, hC, hmin⟩ := D.exists_min_image (fun C => C.card) hne
  exact ⟨C, hC, min_part_le_third hdisj h3 hW hmin⟩

/-- The residual `S \ T` is the union of the parts not yet placed. -/
theorem residual_eq_biUnion {D D' : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (hD' : D' ⊆ D) :
    D.biUnion id \ D'.biUnion id = (D \ D').biUnion id := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, id]
  constructor
  · rintro ⟨⟨C, hC, hxC⟩, hnot⟩
    exact ⟨C, ⟨hC, fun h => hnot ⟨C, h, hxC⟩⟩, hxC⟩
  · rintro ⟨C, ⟨hC, hCD'⟩, hxC⟩
    refine ⟨⟨C, hC, hxC⟩, ?_⟩
    rintro ⟨C', hC', hxC'⟩
    have hne : C' ≠ C := fun h => hCD' (h ▸ hC')
    have hd : Disjoint C' C :=
      hdisj (Finset.mem_coe.2 (hD' hC')) (Finset.mem_coe.2 hC) hne
    exact Finset.disjoint_left.1 hd hxC' hxC

/-- A part not yet placed lies in the residual. -/
theorem part_subset_residual {D D' : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (hD' : D' ⊆ D) {C : Finset α}
    (hC : C ∈ D) (hCD' : C ∉ D') : C ⊆ D.biUnion id \ D'.biUnion id := by
  rw [residual_eq_biUnion hdisj hD']
  intro x hx
  exact Finset.mem_biUnion.2 ⟨C, Finset.mem_sdiff.2 ⟨hC, hCD'⟩, hx⟩

/-- **C1-R16 (the next cycle).**  Under I_B, an element `e ∈ S \ T` lies in a part `C` of
the decomposition that is not yet placed; `C` is disjoint from `T`, and `T ∪ C` again
satisfies I_B (with `D' ∪ {C}`). -/
theorem exists_next_part {D D' : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (hD' : D' ⊆ D) {e : α}
    (heS : e ∈ D.biUnion id) (heT : e ∉ D'.biUnion id) :
    ∃ C ∈ D, C ∉ D' ∧ e ∈ C ∧ Disjoint (D'.biUnion id) C ∧
      D'.biUnion id ∪ C = (insert C D').biUnion id ∧ insert C D' ⊆ D := by
  obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.1 heS
  have hCD' : C ∉ D' := fun h => heT (Finset.mem_biUnion.2 ⟨C, h, heC⟩)
  refine ⟨C, hC, hCD', heC, ?_, ?_, Finset.insert_subset hC hD'⟩
  · have h := part_subset_residual hdisj hD' hC hCD'
    rw [Finset.disjoint_left]
    intro x hxT hxC
    exact (Finset.mem_sdiff.1 (h hxC)).2 hxT
  · rw [Finset.biUnion_insert]
    exact Finset.union_comm _ _

/-- **C1-R18.**  Under I_B with `T ≠ S`, the residual contains a whole part, so
`|S \ T| ≥ k` when every part has at least `k` elements (`if(rem<shortest)return;`,
`fast.cpp:245`). -/
theorem shortest_le_card_residual {D D' : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (hD' : D' ⊆ D) {k : ℕ}
    (hk : ∀ C ∈ D, k ≤ C.card) (hne : D'.biUnion id ≠ D.biUnion id) :
    k ≤ (D.biUnion id \ D'.biUnion id).card := by
  have hsub : D'.biUnion id ⊆ D.biUnion id := Finset.biUnion_subset_biUnion_of_subset_left _ hD'
  have hex : ∃ e, e ∈ D.biUnion id ∧ e ∉ D'.biUnion id := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.Subset.antisymm hsub hcon)
  obtain ⟨e, heS, heT⟩ := hex
  obtain ⟨C, hC, hCD', -, -, -, -⟩ := exists_next_part hdisj hD' heS heT
  exact (hk C hC).trans (Finset.card_le_card (part_subset_residual hdisj hD' hC hCD'))

/-- **C1-R20 (b), general form.**  If the residual is not contained in the part `C`
(not yet placed), it contains a second part, so `|C| + k ≤ |S \ T|`. -/
theorem card_part_add_shortest_le {D D' : Finset (Finset α)}
    (hdisj : (D : Set (Finset α)).PairwiseDisjoint id) (hD' : D' ⊆ D) {k : ℕ}
    (hk : ∀ C ∈ D, k ≤ C.card) {C : Finset α} (hC : C ∈ D) (hCD' : C ∉ D')
    (hnot : ¬ (D.biUnion id \ D'.biUnion id ⊆ C)) :
    C.card + k ≤ (D.biUnion id \ D'.biUnion id).card := by
  obtain ⟨x, hx, hxC⟩ := Finset.not_subset.1 hnot
  obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨C₂, hC₂, hC₂D', hxC₂, -, -, -⟩ := exists_next_part hdisj hD' hxS hxT
  have hne : C ≠ C₂ := fun h => hxC (h ▸ hxC₂)
  have hd : Disjoint C C₂ := hdisj (Finset.mem_coe.2 hC) (Finset.mem_coe.2 hC₂) hne
  have h1 := part_subset_residual hdisj hD' hC hCD'
  have h2 := part_subset_residual hdisj hD' hC₂ hC₂D'
  have h3 := Finset.card_le_card (Finset.union_subset h1 h2)
  rw [Finset.card_union_of_disjoint hd] at h3
  have h4 := hk C₂ hC₂
  omega

end Decomposition

section DecompositionSlices

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- **C1-R14 (b), slices.**  If every part lies in one slice, the number of occupied slices
is at most the number of parts. -/
theorem card_occupied_le_card_parts {D : Finset (Finset (A × P))}
    (hslice : ∀ C ∈ D, ∃ a, ∀ e ∈ C, e.1 = a) :
    ((D.biUnion id).image Prod.fst).card ≤ D.card := by
  have h1 : (D.biUnion id).image Prod.fst ⊆ D.biUnion fun C => C.image Prod.fst := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨C, hC, heC⟩ := Finset.mem_biUnion.1 he
    exact Finset.mem_biUnion.2 ⟨C, hC, Finset.mem_image_of_mem _ heC⟩
  have h2 : (D.biUnion fun C => C.image Prod.fst).card ≤ ∑ C ∈ D, (C.image Prod.fst).card :=
    Finset.card_biUnion_le
  have h3 : ∑ C ∈ D, (C.image Prod.fst).card ≤ ∑ _C ∈ D, 1 := by
    apply Finset.sum_le_sum
    intro C hC
    obtain ⟨a, ha⟩ := hslice C hC
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy
    rw [ha e he, ha e' he']
  have h4 := Finset.card_le_card h1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h3
  omega

/-- **C1-R14 (b), as used.**  `S` is decomposed into parts of size `≥ k`, each inside one
slice.  If `S` occupies at least three slices and `|S| ≤ W`, then `k ≤ W / 3`. -/
theorem shortest_le_third {D : Finset (Finset (A × P))}
    (hdisj : (D : Set (Finset (A × P))).PairwiseDisjoint id)
    (hslice : ∀ C ∈ D, ∃ a, ∀ e ∈ C, e.1 = a)
    (h3 : 3 ≤ ((D.biUnion id).image Prod.fst).card) {W : ℕ} (hW : (D.biUnion id).card ≤ W)
    {k : ℕ} (hk : ∀ C ∈ D, k ≤ C.card) : k ≤ W / 3 :=
  min_part_le_third hdisj (h3.trans (card_occupied_le_card_parts hslice)) hW hk

/-- **C1-R20 (b).**  Under I_B, if the residual `S \ T` does not lie in one slice, then for
every part `C` not yet placed `|C| + k ≤ |S \ T|` (so `|C| ≤ rem - k`: `hi = rem - shortest`
at `fast.cpp:277`), and `2 k ≤ |S \ T|` (`if(rem<2*shortest)return;`, `fast.cpp:274`). -/
theorem card_part_le_of_not_one_slice {D D' : Finset (Finset (A × P))}
    (hdisj : (D : Set (Finset (A × P))).PairwiseDisjoint id) (hD' : D' ⊆ D)
    (hslice : ∀ C ∈ D, ∃ a, ∀ e ∈ C, e.1 = a) {k : ℕ} (hk : ∀ C ∈ D, k ≤ C.card)
    (hns : ¬ ∃ a, ∀ e ∈ D.biUnion id \ D'.biUnion id, e.1 = a) {C : Finset (A × P)}
    (hC : C ∈ D) (hCD' : C ∉ D') :
    C.card + k ≤ (D.biUnion id \ D'.biUnion id).card ∧
      2 * k ≤ (D.biUnion id \ D'.biUnion id).card := by
  have h := card_part_add_shortest_le hdisj hD' hk hC hCD' (fun hsub => hns (by
    obtain ⟨a, ha⟩ := hslice C hC
    exact ⟨a, fun e he => ha e (hsub he)⟩))
  have := hk C hC
  exact ⟨h, by omega⟩

end DecompositionSlices

/-! ## 7. Walks: BFS distance and the weighted return cost (C1-R23, C1-R24)

A graph is given by its edge type `P` and two endpoint maps `e₁ e₂ : P → Vtx` (for the slice
graph `G_a`: `Vtx = U ⊕ V`, `e₁ p = inl (u a p)`, `e₂ p = inr (v a p)`). -/

section Walks

variable {Vtx P : Type*}

/-- The edge `p` joins `x` and `y` (in this direction or the other). -/
def Joins (e₁ e₂ : P → Vtx) (p : P) (x y : Vtx) : Prop :=
  (e₁ p = x ∧ e₂ p = y) ∨ (e₂ p = x ∧ e₁ p = y)

/-- `IsWalk e₁ e₂ x l y`: `l` is a walk from `x` to `y`.  A step `(p, z)` traverses the edge
`p` and arrives at the vertex `z`.  The edges of the walk are `l.map Prod.fst`, the vertices
after the start are `l.map Prod.snd`. -/
inductive IsWalk (e₁ e₂ : P → Vtx) : Vtx → List (P × Vtx) → Vtx → Prop
  | nil (x : Vtx) : IsWalk e₁ e₂ x [] x
  | cons {x y z : Vtx} {p : P} {l : List (P × Vtx)} :
      Joins e₁ e₂ p x y → IsWalk e₁ e₂ y l z → IsWalk e₁ e₂ x ((p, y) :: l) z

/-- A function that changes by at most one along every edge changes by at most the length
along a walk. -/
theorem le_add_walk_length {e₁ e₂ : P → Vtx} (d : Vtx → ℕ)
    (hlip : ∀ p, d (e₁ p) ≤ d (e₂ p) + 1 ∧ d (e₂ p) ≤ d (e₁ p) + 1) {x y : Vtx}
    {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l y) : d x ≤ d y + l.length := by
  induction hw with
  | nil x => simp
  | @cons x y z p l hj _ ih =>
    have h1 : d x ≤ d y + 1 := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact (hlip p).1
      · rw [← h1, ← h2]; exact (hlip p).2
    simp only [List.length_cons]
    omega

/-- **C1-R23 (`walk_length_ge_dist`).**  Let `hops` be a table with `hops t = 0` that
changes by at most one along every edge (the BFS table `dist[a][t]` of `fast.cpp:55–64` has
both properties, with 65535 on the vertices not connected to `t`).  Then every walk from `x`
to `t` has at least `hops x` edges.  So `hops[v] > maxLen - len` (`fast.cpp:210`) proves
that the path cannot be closed within `maxLen` edges.  Not proved here: that the BFS loop
produces such a table. -/
theorem hops_le_walk_length {e₁ e₂ : P → Vtx} (hops : Vtx → ℕ) {t : Vtx} (h0 : hops t = 0)
    (hlip : ∀ p, hops (e₁ p) ≤ hops (e₂ p) + 1 ∧ hops (e₂ p) ≤ hops (e₁ p) + 1) {x : Vtx}
    {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l t) : hops x ≤ l.length := by
  have h := le_add_walk_length hops hlip hw
  omega

variable [DecidableEq P]

/-- The weight of a walk when the edges of `Z` are free: the number of steps whose edge is
not in `Z`. -/
def walkCost (Z : Finset P) : List (P × Vtx) → ℕ
  | [] => 0
  | s :: l => (if s.1 ∈ Z then 0 else 1) + walkCost Z l

theorem walkCost_congr {Z Z' : Finset P} {l : List (P × Vtx)}
    (h : ∀ s ∈ l, (s.1 ∈ Z ↔ s.1 ∈ Z')) : walkCost Z l = walkCost Z' l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have h1 := h s (by simp)
    have h2 := ih (fun s' hs' => h s' (by simp [hs']))
    simp only [walkCost, h1, h2]

/-- **C1-R24 (b), `zero_one_potential_lower_bound`.**  `d s w` is a distance table
(`dist[a][s][w]`): zero on the diagonal and changing by at most one along every edge in its
second argument.  `cost` is any table such that
* `cost w ≤ d t w` (cost ≤ hops),
* `cost` agrees on the two ends of every edge of `Z`,
* `cost w ≤ cost x + d x w` for every end `x` of an edge of `Z` and every `w`.
Then `cost x` is at most the weight of every walk from `x` to `t`, where the edges of `Z`
weigh 0 and all others 1.  (The reviewer's fourth property `cost t = 0` is not needed.)
Not proved here: that the loop `calc` (`fast.cpp:178–205`) ends with a table having these
properties (C1-R24 (a)). -/
theorem cost_le_walkCost {e₁ e₂ : P → Vtx} (Z : Finset P) (d : Vtx → Vtx → ℕ)
    (cost : Vtx → ℕ) {t : Vtx} (hd0 : ∀ x, d x x = 0)
    (hlip : ∀ s p, d s (e₁ p) ≤ d s (e₂ p) + 1 ∧ d s (e₂ p) ≤ d s (e₁ p) + 1)
    (hhops : ∀ w, cost w ≤ d t w)
    (hZeq : ∀ p ∈ Z, cost (e₁ p) = cost (e₂ p))
    (hZrelax : ∀ p ∈ Z, ∀ w, cost w ≤ cost (e₁ p) + d (e₁ p) w ∧
      cost w ≤ cost (e₂ p) + d (e₂ p) w)
    {x : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l t) : cost x ≤ walkCost Z l := by
  have key : ∀ {x y : Vtx} {l : List (P × Vtx)}, IsWalk e₁ e₂ x l y →
      (∀ w, cost w ≤ d y w) → ∀ w r, (∀ s, d s w ≤ d s x + r) →
      cost w ≤ r + walkCost Z l := by
    intro x y l hw
    induction hw with
    | nil x =>
      intro hy w r hwr
      have h1 := hy w
      have h2 := hwr x
      rw [hd0] at h2
      simp only [walkCost]
      omega
    | @cons x y z p l hj _ ih =>
      intro hz w r hwr
      have hxy : ∀ s, d s x ≤ d s y + 1 := by
        intro s
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact (hlip s p).1
        · rw [← h1, ← h2]; exact (hlip s p).2
      by_cases hp : p ∈ Z
      · have h1 : cost w ≤ cost x + d x w := by
          rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [← h1]; exact (hZrelax p hp w).1
          · rw [← h1]; exact (hZrelax p hp w).2
        have h2 : cost x = cost y := by
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hZeq p hp
          · rw [← h1, ← h2]; exact (hZeq p hp).symm
        have h3 := ih hz y 0 (fun s => by omega)
        have h4 := hwr x
        rw [hd0] at h4
        simp only [walkCost, hp, ↓reduceIte]
        omega
      · have h3 := ih hz w (r + 1) (fun s => by
          have := hwr s
          have := hxy s
          omega)
        simp only [walkCost, hp, ↓reduceIte]
        omega
  have h := key hw hhops x 0 (fun s => by omega)
  omega

/-- **C1-R24 (c), the prune `cost[v] > fresh` (`fast.cpp:210`).**  `O` are the odd positions,
`used` the positions already used in this slice, `orig` the first edge of the cycle, and
`Z` the set built by `calc`: odd, unused, different from `orig`.  A completion of the current
path from `x` to the target `t` that avoids the used edges and `orig` contains at least
`cost x` fresh edges (edges at positions that are not odd). -/
theorem cost_le_fresh_count {e₁ e₂ : P → Vtx} (O used : Finset P) (orig : P)
    (d : Vtx → Vtx → ℕ) (cost : Vtx → ℕ) {t : Vtx} (hd0 : ∀ x, d x x = 0)
    (hlip : ∀ s p, d s (e₁ p) ≤ d s (e₂ p) + 1 ∧ d s (e₂ p) ≤ d s (e₁ p) + 1)
    (hhops : ∀ w, cost w ≤ d t w)
    (hZeq : ∀ p ∈ O, p ∉ used → p ≠ orig → cost (e₁ p) = cost (e₂ p))
    (hZrelax : ∀ p ∈ O, p ∉ used → p ≠ orig → ∀ w,
      cost w ≤ cost (e₁ p) + d (e₁ p) w ∧ cost w ≤ cost (e₂ p) + d (e₂ p) w)
    {x : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l t)
    (hl : ∀ s ∈ l, s.1 ∉ used ∧ s.1 ≠ orig) : cost x ≤ walkCost O l := by
  have hmem : ∀ p, p ∈ O.filter (fun p => p ∉ used ∧ p ≠ orig) ↔ p ∈ O ∧ p ∉ used ∧ p ≠ orig :=
    fun p => Finset.mem_filter
  have h := cost_le_walkCost (O.filter fun p => p ∉ used ∧ p ≠ orig) d cost hd0 hlip hhops
    (fun p hp => hZeq p ((hmem p).1 hp).1 ((hmem p).1 hp).2.1 ((hmem p).1 hp).2.2)
    (fun p hp => hZrelax p ((hmem p).1 hp).1 ((hmem p).1 hp).2.1 ((hmem p).1 hp).2.2) hw
  rw [walkCost_congr (Z' := O) (fun s hs => by
    rw [hmem]
    exact ⟨fun h => h.1, fun h => ⟨h, hl s hs⟩⟩)] at h
  exact h

end Walks

section WalkPrefix

variable {Vtx P : Type*} {e₁ e₂ : P → Vtx}

/-- If a walk from `x` arrives at `z` at some step, a nonempty initial part of it is a walk
from `x` to `z`. -/
theorem IsWalk.exists_prefix {x y z : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l y) :
    z ∈ l.map Prod.snd → ∃ l₂ l₃, l = l₂ ++ l₃ ∧ l₂ ≠ [] ∧ IsWalk e₁ e₂ x l₂ z := by
  induction hw with
  | nil x => intro hz; simp at hz
  | @cons x y' y p l hj hw' ih =>
    intro hz
    rw [List.map_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · have hz' : z = y' := hz
      subst hz'
      exact ⟨[(p, z)], l, rfl, by simp, IsWalk.cons hj (IsWalk.nil z)⟩
    · obtain ⟨l₂, l₃, h1, _, h3⟩ := ih hz
      exact ⟨(p, y') :: l₂, l₃, by rw [h1]; rfl, by simp, IsWalk.cons hj h3⟩

end WalkPrefix

/-! ## 8. Even edge sets and circuits (C1-R14 (a), link to C1-R15)

Evenness of an edge set is expressed through its boundary modulo 2.  A *circuit* is a
minimal nonempty even edge set.  `veblen` decomposes every even edge set into circuits;
`IsCircuit.exists_path` shows that a circuit is, through each of its edges `p`, the edge
`p` together with a simple path joining the two ends of `p` — the object that
`Path::rec` (`fast.cpp:207–228`) enumerates. -/

section Circuits

variable {Vtx P : Type*} [DecidableEq Vtx] [DecidableEq P]

/-- Indicator of a vertex. -/
def dlt (x : Vtx) : Vtx → ZMod 2 := fun z => if x = z then 1 else 0

/-- Boundary of an edge modulo 2: the sum of the indicators of its two ends. -/
def edgeBd (e₁ e₂ : P → Vtx) (p : P) : Vtx → ZMod 2 := dlt (e₁ p) + dlt (e₂ p)

/-- Every vertex has even degree in the edge set `X` (a loop counts twice). -/
def IsEvenSet (e₁ e₂ : P → Vtx) (X : Finset P) : Prop := ∑ p ∈ X, edgeBd e₁ e₂ p = 0

/-- A circuit: a nonempty even edge set none of whose proper nonempty subsets is even.
By `IsCircuit.exists_path` this is the edge set of a simple cycle. -/
def IsCircuit (e₁ e₂ : P → Vtx) (C : Finset P) : Prop :=
  C.Nonempty ∧ IsEvenSet e₁ e₂ C ∧ ∀ X, X ⊆ C → X.Nonempty → IsEvenSet e₁ e₂ X → X = C

omit [DecidableEq Vtx] [DecidableEq P] in
theorem fun_add_self (f : Vtx → ZMod 2) : f + f = 0 := by
  funext z
  exact zmod2_add_self _

variable {e₁ e₂ : P → Vtx}

omit [DecidableEq P] in
theorem edgeBd_of_joins {p : P} {x y : Vtx} (h : Joins e₁ e₂ p x y) :
    edgeBd e₁ e₂ p = dlt x + dlt y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; rfl
  · rw [← h1, ← h2]
    show dlt (e₁ p) + dlt (e₂ p) = dlt (e₂ p) + dlt (e₁ p)
    exact add_comm _ _

omit [DecidableEq P] in
/-- The boundaries of the edges of a walk from `x` to `y` add up to `δ_x + δ_y`. -/
theorem sum_edgeBd_walk {x y : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l y) :
    (l.map fun s => edgeBd e₁ e₂ s.1).sum = dlt x + dlt y := by
  induction hw with
  | nil x => simp [fun_add_self]
  | @cons x y z p l hj _ ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, edgeBd_of_joins hj, add_assoc, ← add_assoc (dlt y), fun_add_self, zero_add]

/-- The same for a trail (no repeated edge), as a sum over its edge set. -/
theorem sum_edgeBd_toFinset {x y : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l y)
    (hnd : (l.map Prod.fst).Nodup) :
    ∑ p ∈ (l.map Prod.fst).toFinset, edgeBd e₁ e₂ p = dlt x + dlt y := by
  rw [List.sum_toFinset _ hnd, List.map_map]
  exact sum_edgeBd_walk hw

theorem IsEvenSet.sdiff {X E : Finset P} (hE : IsEvenSet e₁ e₂ E) (hX : IsEvenSet e₁ e₂ X)
    (h : X ⊆ E) : IsEvenSet e₁ e₂ (E \ X) := by
  have h1 := Finset.sum_sdiff (f := edgeBd e₁ e₂) h
  unfold IsEvenSet at *
  rw [hE, hX, add_zero] at h1
  exact h1

omit [DecidableEq P] in
/-- A nonempty even edge set contains a circuit. -/
theorem exists_circuit_subset {E : Finset P} (hE : IsEvenSet e₁ e₂ E) (hne : E.Nonempty) :
    ∃ C, C ⊆ E ∧ IsCircuit e₁ e₂ C := by
  classical
  have hc : (E.powerset.filter fun X => X.Nonempty ∧ IsEvenSet e₁ e₂ X).Nonempty :=
    ⟨E, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl _), hne, hE⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image _ (fun X : Finset P => X.card) hc
  obtain ⟨hCE, hCne, hCev⟩ := Finset.mem_filter.1 hC
  refine ⟨C, Finset.mem_powerset.1 hCE, hCne, hCev, ?_⟩
  intro X hXC hXne hXev
  have hX : X ∈ E.powerset.filter fun X => X.Nonempty ∧ IsEvenSet e₁ e₂ X :=
    Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (hXC.trans (Finset.mem_powerset.1 hCE)), hXne, hXev⟩
  exact Finset.eq_of_subset_of_card_le hXC (hmin X hX)

/-- **C1-R14 (a), Veblen's theorem.**  Every even edge set is a disjoint union of circuits
(minimal nonempty even edge sets). -/
theorem veblen : ∀ E : Finset P, IsEvenSet e₁ e₂ E →
    ∃ D : Finset (Finset P), (D : Set (Finset P)).PairwiseDisjoint id ∧ D.biUnion id = E ∧
      ∀ C ∈ D, IsCircuit e₁ e₂ C := by
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hE
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    · obtain ⟨C, hCE, hC⟩ := exists_circuit_subset hE hne
      have hlt : E \ C ⊂ E := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
        obtain ⟨x, hx⟩ := hC.1
        have hx' : x ∈ E \ C := by rw [h]; exact hCE hx
        exact (Finset.mem_sdiff.1 hx').2 hx
      obtain ⟨D, hD1, hD2, hD3⟩ := ih (E \ C) hlt (hE.sdiff hC.2.1 hCE)
      refine ⟨insert C D, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hD1.insert (fun X hX _ => ?_)
        have hXsub : X ⊆ E \ C := by
          rw [← hD2]
          exact Finset.subset_biUnion_of_mem id (Finset.mem_coe.1 hX)
        show Disjoint C X
        rw [Finset.disjoint_left]
        intro x hxC hxX
        exact (Finset.mem_sdiff.1 (hXsub hxX)).2 hxC
      · rw [Finset.biUnion_insert, hD2]
        exact Finset.union_sdiff_of_subset hCE
      · intro X hX
        rcases Finset.mem_insert.1 hX with rfl | hX
        · exact hC
        · exact hD3 X hX

/-- In a circuit minus one of its edges there is no closed trail. -/
theorem IsCircuit.no_closed_trail {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P}
    (hp : p ∈ C) {x : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l x)
    (hnd : (l.map Prod.fst).Nodup) (hsub : ∀ s ∈ l, s.1 ∈ C.erase p) : l = [] := by
  by_contra hne
  have hev : IsEvenSet e₁ e₂ (l.map Prod.fst).toFinset := by
    unfold IsEvenSet
    rw [sum_edgeBd_toFinset hw hnd, fun_add_self]
  have hXC : (l.map Prod.fst).toFinset ⊆ C := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    exact Finset.mem_of_mem_erase (hsub s hs)
  have hXne : (l.map Prod.fst).toFinset.Nonempty := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil l hne
    exact ⟨s.1, List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩)⟩
  have h := hC.2.2 _ hXC hXne hev
  have hp' : p ∈ (l.map Prod.fst).toFinset := by rw [h]; exact hp
  obtain ⟨s, hs, hsp⟩ := List.mem_map.1 (List.mem_toFinset.1 hp')
  have h2 := hsub s hs
  rw [hsp] at h2
  exact (Finset.notMem_erase p C) h2

/-- In a circuit minus one of its edges every trail is a simple path: it visits pairwise
distinct vertices. -/
theorem IsCircuit.trail_nodup {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P} (hp : p ∈ C)
    {x y : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l y) :
    (l.map Prod.fst).Nodup → (∀ s ∈ l, s.1 ∈ C.erase p) → (x :: l.map Prod.snd).Nodup := by
  induction hw with
  | nil x => intro _ _; simp
  | @cons x y' y q l hj hw' ih =>
    intro hnd hsub
    have hnd0 := hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    have hsub' : ∀ s ∈ l, s.1 ∈ C.erase p := fun s hs => hsub s (List.mem_cons_of_mem _ hs)
    have ih' := ih hnd.2 hsub'
    rw [List.nodup_cons]
    refine ⟨?_, ih'⟩
    intro hx
    obtain ⟨l₂, l₃, h1, h2, h3⟩ := (IsWalk.cons hj hw').exists_prefix hx
    have hnd₂ : (l₂.map Prod.fst).Nodup := by
      rw [h1, List.map_append] at hnd0
      exact (List.nodup_append.1 hnd0).1
    have hsub₂ : ∀ s ∈ l₂, s.1 ∈ C.erase p := fun s hs =>
      hsub s (by rw [h1]; exact List.mem_append_left _ hs)
    exact h2 (hC.no_closed_trail hp h3 hnd₂ hsub₂)

omit [DecidableEq Vtx] in
theorem length_le_card_of_nodup {Y : Finset P} {l : List (P × Vtx)}
    (hnd : (l.map Prod.fst).Nodup) (hsub : ∀ s ∈ l, s.1 ∈ Y) : l.length ≤ Y.card := by
  have h1 : (l.map Prod.fst).toFinset ⊆ Y := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    exact hsub s hs
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at h2
  exact h2

/-- A trail inside `C \ {p}` that ends at `e₂ p` and does not start at `e₁ p` can be
extended backwards by a new edge of `C \ {p}`. -/
theorem IsCircuit.exists_extension {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P}
    (hp : p ∈ C) {x : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l (e₂ p))
    (hnd : (l.map Prod.fst).Nodup) (hsub : ∀ s ∈ l, s.1 ∈ C.erase p) (hx : x ≠ e₁ p) :
    ∃ q x', Joins e₁ e₂ q x' x ∧ q ∈ C.erase p ∧ q ∉ l.map Prod.fst := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (l.map Prod.fst).toFinset := ⟨_, rfl⟩
  have hYsub : Y ⊆ C.erase p := by
    intro q hq
    rw [hY] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    exact hsub s hs
  have hpY : p ∉ Y := fun h => Finset.notMem_erase p C (hYsub h)
  have hYC : insert p Y ⊆ C := Finset.insert_subset hp (hYsub.trans (Finset.erase_subset _ _))
  have hsumC : ∑ q ∈ C, edgeBd e₁ e₂ q x = 0 := by
    have h := congrFun hC.2.1 x
    rw [Finset.sum_apply] at h
    exact h
  have hsumY : ∑ q ∈ Y, edgeBd e₁ e₂ q x = dlt x x + dlt (e₂ p) x := by
    have h := congrFun (sum_edgeBd_toFinset hw hnd) x
    rw [Finset.sum_apply, ← hY] at h
    exact h
  have h1 : ∑ q ∈ insert p Y, edgeBd e₁ e₂ q x
      = edgeBd e₁ e₂ p x + ∑ q ∈ Y, edgeBd e₁ e₂ q x := Finset.sum_insert hpY
  have h2 : ∑ q ∈ C \ insert p Y, edgeBd e₁ e₂ q x + ∑ q ∈ insert p Y, edgeBd e₁ e₂ q x
      = ∑ q ∈ C, edgeBd e₁ e₂ q x := Finset.sum_sdiff hYC
  have hpx : edgeBd e₁ e₂ p x = dlt (e₁ p) x + dlt (e₂ p) x := rfl
  have hdx : dlt x x = 1 := by simp [dlt]
  have hdu : dlt (e₁ p) x = 0 := by simp [dlt, hx.symm]
  have hR : ∑ q ∈ C \ insert p Y, edgeBd e₁ e₂ q x = 1 := by
    rw [h1, hsumC, hsumY, hpx, hdx, hdu] at h2
    generalize dlt (e₂ p) x = a at h2
    generalize ∑ q ∈ C \ insert p Y, edgeBd e₁ e₂ q x = R at h2 ⊢
    revert a R
    decide
  obtain ⟨q, hq, hqx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ q ∈ C \ insert p Y, edgeBd e₁ e₂ q x ≠ 0 by rw [hR]; exact one_ne_zero)
  have hends : e₁ q = x ∨ e₂ q = x := by
    by_contra hcon
    rw [not_or] at hcon
    apply hqx
    show dlt (e₁ q) x + dlt (e₂ q) x = 0
    simp [dlt, hcon.1, hcon.2]
  obtain ⟨hqC, hqn⟩ := Finset.mem_sdiff.1 hq
  have hqp : q ≠ p := fun h => hqn (h ▸ Finset.mem_insert_self p Y)
  have hqY : q ∉ l.map Prod.fst := fun h =>
    hqn (Finset.mem_insert_of_mem (by rw [hY]; exact List.mem_toFinset.2 h))
  rcases hends with h | h
  · exact ⟨q, e₂ q, Or.inr ⟨rfl, h⟩, Finset.mem_erase.2 ⟨hqp, hqC⟩, hqY⟩
  · exact ⟨q, e₁ q, Or.inl ⟨rfl, h⟩, Finset.mem_erase.2 ⟨hqp, hqC⟩, hqY⟩

theorem IsCircuit.exists_trail_aux {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P}
    (hp : p ∈ C) : ∀ n : ℕ, ∀ (x : Vtx) (l : List (P × Vtx)), IsWalk e₁ e₂ x l (e₂ p) →
      (l.map Prod.fst).Nodup → (∀ s ∈ l, s.1 ∈ C.erase p) →
      (C.erase p).card ≤ l.length + n →
      ∃ l', IsWalk e₁ e₂ (e₁ p) l' (e₂ p) ∧ (l'.map Prod.fst).Nodup ∧
        ∀ s ∈ l', s.1 ∈ C.erase p := by
  intro n
  induction n with
  | zero =>
    intro x l hw hnd hsub hcard
    by_cases hx : x = e₁ p
    · subst hx; exact ⟨l, hw, hnd, hsub⟩
    · obtain ⟨q, x', hj, hqC, hql⟩ := hC.exists_extension hp hw hnd hsub hx
      have hnd' : (((q, x) :: l).map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]; exact ⟨hql, hnd⟩
      have hsub' : ∀ s ∈ (q, x) :: l, s.1 ∈ C.erase p := by
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hqC
        · exact hsub s hs
      have h := length_le_card_of_nodup hnd' hsub'
      simp only [List.length_cons] at h
      omega
  | succ n ih =>
    intro x l hw hnd hsub hcard
    by_cases hx : x = e₁ p
    · subst hx; exact ⟨l, hw, hnd, hsub⟩
    · obtain ⟨q, x', hj, hqC, hql⟩ := hC.exists_extension hp hw hnd hsub hx
      have hnd' : (((q, x) :: l).map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]; exact ⟨hql, hnd⟩
      have hsub' : ∀ s ∈ (q, x) :: l, s.1 ∈ C.erase p := by
        intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hqC
        · exact hsub s hs
      exact ih x' ((q, x) :: l) (IsWalk.cons hj hw) hnd' hsub'
        (by simp only [List.length_cons]; omega)

/-- **A circuit is a simple cycle (C1-R14 (a), and the correspondence used by C1-R15).**
Let `C` be a circuit and `p ∈ C` any of its edges.  Then `C \ {p}` is the edge set of a
simple path from one end of `p` to the other: a walk `l` from `e₁ p` to `e₂ p` whose
vertices `e₁ p :: l.map Prod.snd` are pairwise distinct, whose edges are pairwise distinct,
and whose edge set is exactly `C \ {p}`.  In particular `l.length = |C| - 1`. -/
theorem IsCircuit.exists_path {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P} (hp : p ∈ C) :
    ∃ l : List (P × Vtx), IsWalk e₁ e₂ (e₁ p) l (e₂ p) ∧ (e₁ p :: l.map Prod.snd).Nodup ∧
      (l.map Prod.fst).Nodup ∧ (l.map Prod.fst).toFinset = C.erase p := by
  obtain ⟨l, hw, hnd, hsub⟩ := hC.exists_trail_aux hp (C.erase p).card (e₂ p) []
    (IsWalk.nil _) (by simp) (by simp) (by simp)
  refine ⟨l, hw, hC.trail_nodup hp hw hnd hsub, hnd, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (l.map Prod.fst).toFinset := ⟨_, rfl⟩
  rw [← hY]
  have hYsub : Y ⊆ C.erase p := by
    intro q hq
    rw [hY] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
    exact hsub s hs
  have hpY : p ∉ Y := fun h => Finset.notMem_erase p C (hYsub h)
  have hev : IsEvenSet e₁ e₂ (insert p Y) := by
    unfold IsEvenSet
    rw [Finset.sum_insert hpY, hY, sum_edgeBd_toFinset hw hnd]
    exact fun_add_self _
  have hXC : insert p Y ⊆ C := Finset.insert_subset hp (hYsub.trans (Finset.erase_subset _ _))
  have h := hC.2.2 _ hXC ⟨p, Finset.mem_insert_self p Y⟩ hev
  rw [← h, Finset.erase_insert hpY]

/-- The length of the path of `IsCircuit.exists_path` is `|C| - 1`. -/
theorem IsCircuit.exists_path_length {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P}
    (hp : p ∈ C) : ∃ l : List (P × Vtx), IsWalk e₁ e₂ (e₁ p) l (e₂ p) ∧
      (e₁ p :: l.map Prod.snd).Nodup ∧ (l.map Prod.fst).toFinset = C.erase p ∧
      l.length + 1 = C.card := by
  obtain ⟨l, hw, hv, hnd, hE⟩ := hC.exists_path hp
  refine ⟨l, hw, hv, hE, ?_⟩
  have h1 := List.toFinset_card_of_nodup hnd
  rw [hE, Finset.card_erase_of_mem hp, List.length_map] at h1
  have h2 := Finset.card_pos.2 ⟨p, hp⟩
  omega

end Circuits

/-! ### Circuits of the slice graphs -/

section BipartiteCircuits

variable {P U V : Type*} [DecidableEq P] [DecidableEq U] [DecidableEq V]

omit [DecidableEq P] in
theorem sum_edgeBd_apply_inl (eu : P → U) (ev : P → V) (X : Finset P) (x : U) :
    (∑ p ∈ X, edgeBd (fun p => (Sum.inl (eu p) : U ⊕ V)) (fun p => Sum.inr (ev p)) p)
      (Sum.inl x) = (fib eu X x : ZMod 2) := by
  rw [Finset.sum_apply]
  unfold fib
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro p _
  simp [edgeBd, dlt]

omit [DecidableEq P] in
theorem sum_edgeBd_apply_inr (eu : P → U) (ev : P → V) (X : Finset P) (y : V) :
    (∑ p ∈ X, edgeBd (fun p => (Sum.inl (eu p) : U ⊕ V)) (fun p => Sum.inr (ev p)) p)
      (Sum.inr y) = (fib ev X y : ZMod 2) := by
  rw [Finset.sum_apply]
  unfold fib
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro p _
  simp [edgeBd, dlt]

omit [DecidableEq P] in
/-- For a bipartite graph, "even edge set" is "even at every `U`-vertex and at every
`V`-vertex". -/
theorem isEvenSet_bipartite_iff (eu : P → U) (ev : P → V) (X : Finset P) :
    IsEvenSet (fun p => (Sum.inl (eu p) : U ⊕ V)) (fun p => Sum.inr (ev p)) X ↔
      FibEven eu X ∧ FibEven ev X := by
  unfold IsEvenSet
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have h1 := h (Sum.inl x)
      rw [sum_edgeBd_apply_inl] at h1
      exact ZMod.natCast_eq_zero_iff_even.1 h1
    · have h1 := h (Sum.inr y)
      rw [sum_edgeBd_apply_inr] at h1
      exact ZMod.natCast_eq_zero_iff_even.1 h1
  · rintro ⟨hu, hv⟩ z
    rcases z with x | y
    · rw [sum_edgeBd_apply_inl]
      exact ZMod.natCast_eq_zero_iff_even.2 (hu x)
    · rw [sum_edgeBd_apply_inr]
      exact ZMod.natCast_eq_zero_iff_even.2 (hv y)

end BipartiteCircuits

section SliceCircuits

variable {A P U V : Type*} [DecidableEq A] [DecidableEq P] [DecidableEq U] [DecidableEq V]

omit [DecidableEq P] in
/-- The part of an even support inside one slice is even. -/
theorem fibEven_filter_slice (u : A → P → U) {S : Finset (A × P)} (h : FibEven (vtx u) S)
    (a : A) : FibEven (vtx u) (S.filter fun e => e.1 = a) := by
  intro y
  by_cases hy : y.1 = a
  · have h1 : (S.filter fun e => e.1 = a).filter (fun e => vtx u e = y)
        = S.filter (fun e => vtx u e = y) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        have h4 : e.1 = y.1 := congrArg Prod.fst h3
        rw [h4, hy]
    unfold fib
    rw [h1]
    exact h y
  · have h1 : (S.filter fun e => e.1 = a).filter (fun e => vtx u e = y) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 he
      have h2 := (Finset.mem_filter.1 h1).2
      have h4 : e.1 = y.1 := congrArg Prod.fst h3
      exact hy (h4.symm.trans h2)
    unfold fib
    rw [h1]
    simp

/-- The graph of all slices together: edges `A × P`, the edge `(a, p)` joins the
`U`-vertex `(a, u a p)` and the `V`-vertex `(a, v a p)`. -/
abbrev IsSliceCircuit (u : A → P → U) (v : A → P → V) (C : Finset (A × P)) : Prop :=
  IsCircuit (fun e => (Sum.inl (vtx u e) : A × U ⊕ A × V)) (fun e => Sum.inr (vtx v e)) C

omit [DecidableEq P] in
/-- A circuit of the union of the slice graphs lies in one slice. -/
theorem IsSliceCircuit.one_slice {u : A → P → U} {v : A → P → V} {C : Finset (A × P)}
    (hC : IsSliceCircuit u v C) : ∃ a, ∀ e ∈ C, e.1 = a := by
  obtain ⟨⟨a, p⟩, he⟩ := hC.1
  refine ⟨a, ?_⟩
  obtain ⟨hu, hv⟩ := (isEvenSet_bipartite_iff _ _ _).1 hC.2.1
  have hX : C.filter (fun e => e.1 = a) = C := by
    apply hC.2.2 (C.filter fun e => e.1 = a) (Finset.filter_subset _ _)
      ⟨(a, p), Finset.mem_filter.2 ⟨he, rfl⟩⟩
    rw [isEvenSet_bipartite_iff]
    exact ⟨fibEven_filter_slice u hu a, fibEven_filter_slice v hv a⟩
  intro e heC
  rw [← hX] at heC
  exact (Finset.mem_filter.1 heC).2

/-- **C1-R14 (a) for the slice graphs.**  Assume every slice graph is simple (C1-R2 (4)).
A support `S` that satisfies all vertex rows is a disjoint union of circuits, each inside
one slice, of even length at least 4.  (Condition (P) is not needed here.) -/
theorem exists_cycle_decomposition (u : A → P → U) (v : A → P → V)
    (hsimple : ∀ a p q, u a p = u a q → v a p = v a q → p = q) {S : Finset (A × P)}
    (hu : FibEven (vtx u) S) (hv : FibEven (vtx v) S) :
    ∃ D : Finset (Finset (A × P)), (D : Set (Finset (A × P))).PairwiseDisjoint id ∧
      D.biUnion id = S ∧
      ∀ C ∈ D, IsSliceCircuit u v C ∧ (∃ a, ∀ e ∈ C, e.1 = a) ∧ 4 ≤ C.card ∧ Even C.card := by
  obtain ⟨D, hD1, hD2, hD3⟩ := veblen (e₁ := fun e => (Sum.inl (vtx u e) : A × U ⊕ A × V))
    (e₂ := fun e => Sum.inr (vtx v e)) S ((isEvenSet_bipartite_iff _ _ _).2 ⟨hu, hv⟩)
  refine ⟨D, hD1, hD2, fun C hC => ?_⟩
  have hCc : IsSliceCircuit u v C := hD3 C hC
  obtain ⟨hCu, hCv⟩ := (isEvenSet_bipartite_iff _ _ _).1 hCc.2.1
  refine ⟨hCc, hCc.one_slice, ?_, even_card_of_fibEven hCu⟩
  refine four_le_card_of_even (vtx u) (vtx v) ?_ hCu hCv hCc.1
  rintro ⟨a, p⟩ ⟨a', q⟩ h1 h2
  have ha : a = a' := congrArg Prod.fst h1
  subst ha
  have hp : p = q := hsimple a p q (congrArg Prod.snd h1) (congrArg Prod.snd h2)
  rw [hp]

end SliceCircuits

/-! ## 9. Link with the shared `Sector` (C1-R3, R4, R7, R16) -/

section SectorBridge

theorem supp_indicator {Q : Type*} [Fintype Q] [DecidableEq Q] (T : Finset Q) :
    supp (indicator T) = T := by
  ext q
  rw [mem_supp]
  unfold indicator
  by_cases h : q ∈ T <;> simp [h]

theorem parityOn_eq_card {Q : Type*} [Fintype Q] [DecidableEq Q] (s : Finset Q)
    (w : Q → ZMod 2) : parityOn s w = ((supp w ∩ s).card : ZMod 2) := by
  unfold parityOn
  have h : ∀ q ∈ s, w q = if q ∈ supp w then 1 else 0 := by
    intro q _
    by_cases hq : q ∈ supp w
    · simp only [hq, ↓reduceIte]
      exact zmod2_ne_zero.1 (mem_supp.1 hq)
    · simp only [hq, ↓reduceIte]
      by_contra h
      exact hq (mem_supp.2 h)
  have h2 : s.filter (fun q => q ∈ supp w) = supp w ∩ s := by
    ext q
    rw [Finset.mem_filter, Finset.mem_inter, and_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_boole, h2]

/-- A row that is the fibre of `f` over `y` is satisfied by `w` iff the fibre of `supp w`
over `y` is even. -/
theorem parityOn_fibre_eq_zero_iff {Q β : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq β]
    (f : Q → β) (y : β) (w : Q → ZMod 2) :
    parityOn (univ.filter fun e => f e = y) w = 0 ↔ Even (fib f (supp w) y) := by
  rw [parityOn_eq_card, ZMod.natCast_eq_zero_iff_even]
  have h : supp w ∩ univ.filter (fun e => f e = y) = (supp w).filter fun e => f e = y := by
    ext q
    simp
  unfold fib
  rw [h]

variable {A P U V : Type*} [Fintype A] [Fintype P] [DecidableEq A] [DecidableEq P]
  [DecidableEq U] [DecidableEq V]

/-- The rows of the syndrome matrix in slice coordinates (C1-R2 (2), (3)): one row per
position, one per `U`-vertex of each slice graph, one per `V`-vertex of each slice graph. -/
def gridChecks (u : A → P → U) (v : A → P → V) : P ⊕ (A × U) ⊕ (A × V) → Finset (A × P)
  | Sum.inl p => univ.filter fun e => e.2 = p
  | Sum.inr (Sum.inl y) => univ.filter fun e => vtx u e = y
  | Sum.inr (Sum.inr y) => univ.filter fun e => vtx v e = y

/-- **C1-R3 (kernel characterisation).**  `w` has zero syndrome for the rows `gridChecks`
iff (P) every position is used an even number of times and (G) every vertex of every slice
graph has even degree. -/
theorem mem_kerOf_gridChecks (u : A → P → U) (v : A → P → V) (w : A × P → ZMod 2) :
    w ∈ kerOf (gridChecks u v) ↔
      PosEven (supp w) ∧ FibEven (vtx u) (supp w) ∧ FibEven (vtx v) (supp w) := by
  constructor
  · intro h
    refine ⟨fun p => ?_, fun y => ?_, fun y => ?_⟩
    · exact (parityOn_fibre_eq_zero_iff Prod.snd p w).1 (h (Sum.inl p))
    · exact (parityOn_fibre_eq_zero_iff (vtx u) y w).1 (h (Sum.inr (Sum.inl y)))
    · exact (parityOn_fibre_eq_zero_iff (vtx v) y w).1 (h (Sum.inr (Sum.inr y)))
  · rintro ⟨h1, h2, h3⟩ i
    rcases i with p | y | y
    · exact (parityOn_fibre_eq_zero_iff Prod.snd p w).2 (h1 p)
    · exact (parityOn_fibre_eq_zero_iff (vtx u) y w).2 (h2 y)
    · exact (parityOn_fibre_eq_zero_iff (vtx v) y w).2 (h3 y)

/-- **C1-R4.**  If every zero-syndrome operator satisfies the position checks, the all-ones
vector is a check (the position rows partition the qubits), so the shared
`even_wt_of_ones_check` and `Sector.Excluded.succ_of_even` apply. -/
theorem isCheck_ones_of_posEven {K : Submodule (ZMod 2) (A × P → ZMod 2)}
    (hK : ∀ w ∈ K, PosEven (supp w)) : IsCheck K (fun _ => 1) := by
  intro w hw
  unfold dot
  simp only [one_mul]
  rw [sum_eq_wt]
  exact ZMod.natCast_eq_zero_iff_even.2 (even_card_of_fibEven (hK w hw))

/-- **C1-R4, as used.**  For the lifted-grid rows every zero-syndrome operator has even
weight, so excluding all logicals up to an even `W` (30) excludes them up to `W + 1` (31). -/
theorem excluded_succ_of_even {C : Sector (A × P)} (u : A → P → U) (v : A → P → V)
    (hK : C.K = kerOf (gridChecks u v)) {W : ℕ} (hW : Even W) (hex : C.Excluded W) :
    C.Excluded (W + 1) :=
  hex.succ_of_even hW (isCheck_ones_of_posEven (fun w hw => by
    rw [hK] at hw
    exact ((mem_kerOf_gridChecks u v w).1 hw).1))

omit [Fintype A] [Fintype P] [DecidableEq A] [DecidableEq P] in
/-- **C1-R7, as used.**  A partial support `T` of a minimum-weight logical meets a
stabilizer of weight 8 in at most 4 qubits (`if(++sc[…]>4)ok=false;`, `fast.cpp:165`).
This is the shared `IsMinLogical.two_mul_inter_le`; `C.S ≤ C.K` (`hx·hzᵀ = 0`) is part of
the structure `Sector`. -/
theorem card_inter_stabilizer_le_four {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q}
    {w g : Q → ZMod 2} (hw : C.IsMinLogical w) (hg : g ∈ C.S) (h8 : wt g = 8)
    {T : Finset Q} (hT : T ⊆ supp w) : (T ∩ supp g).card ≤ 4 := by
  have h1 := hw.two_mul_inter_le hg
  have h2 : (T ∩ supp g).card ≤ (supp w ∩ supp g).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hT)
  omega

/-- **C1-R16, first claim (`O(T) ≠ ∅`), from C1-R3 and C1-R6.**  Let `w` be a
minimum-weight logical of a sector whose zero-syndrome space contains every vector
satisfying (P) and (G).  A nonempty proper subset `T` of `supp w` that satisfies (G) (for
instance a union of cycles) has an odd position. -/
theorem oddPos_nonempty_of_proper {C : Sector (A × P)} (u : A → P → U) (v : A → P → V)
    (hK : ∀ x : A × P → ZMod 2, PosEven (supp x) → FibEven (vtx u) (supp x) →
      FibEven (vtx v) (supp x) → x ∈ C.K)
    {w : A × P → ZMod 2} (hw : C.IsMinLogical w) {T : Finset (A × P)} (hT : T ⊆ supp w)
    (hne : T.Nonempty) (hneq : T ≠ supp w) (hTu : FibEven (vtx u) T)
    (hTv : FibEven (vtx v) T) : (oddPos T).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hpos : PosEven T := by
    intro p
    by_contra hodd
    have h1 : p ∈ oddPos T := mem_oddFib.2 (Nat.not_even_iff_odd.1 hodd)
    rw [hempty] at h1
    exact Finset.notMem_empty p h1
  have hsupp : supp (indicator T) = T := supp_indicator T
  have hmem : indicator T ∈ C.K :=
    hK _ (by rw [hsupp]; exact hpos) (by rw [hsupp]; exact hTu) (by rw [hsupp]; exact hTv)
  rcases hw.eq_zero_or_eq_of_supp_subset hmem (by rw [hsupp]; exact hT) with h | h
  · have h1 : T = ∅ := by rw [← hsupp, h, supp_zero]
    exact hne.ne_empty h1
  · exact hneq (by rw [← hsupp, h])

end SectorBridge

/-! ## 10. Membership in the stabilizer span (C1-R5) -/

section Echelon

variable {Q ι : Type*} [LinearOrder Q] [Fintype ι]

/-- **C1-R5, the mathematical core.**  `b i` are the stored basis vectors, `lead i` the index
at which `b i` is stored: its highest set bit (`basis[p]`, `fast.cpp:69–73`); distinct
vectors are stored at distinct indices.  A vector whose highest set bit `q₀` is not one of
these indices is not in the span of the `b i`. -/
theorem notMem_span_of_top_notMem_lead (b : ι → Q → ZMod 2) (lead : ι → Q)
    (hlead : ∀ i, b i (lead i) = 1) (htop : ∀ i q, lead i < q → b i q = 0)
    (hinj : Function.Injective lead) {r : Q → ZMod 2} {q₀ : Q} (hr : r q₀ = 1)
    (hrtop : ∀ q, q₀ < q → r q = 0) (hq₀ : ∀ i, lead i ≠ q₀) :
    r ∉ Submodule.span (ZMod 2) (Set.range b) := by
  classical
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 hmem
  by_cases hne : (Finset.univ.filter fun i => c i ≠ 0).Nonempty
  · obtain ⟨i, his, hmax⟩ := Finset.exists_max_image _ lead hne
    have hci : c i = 1 := zmod2_ne_zero.1 (Finset.mem_filter.1 his).2
    have hle : ∀ j, c j ≠ 0 → lead j ≤ lead i := fun j hj =>
      hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    have h1 : r (lead i) = 1 := by
      rw [← hc, Finset.sum_apply, Finset.sum_eq_single i]
      · simp [hci, hlead i]
      · intro j _ hji
        by_cases hj : c j = 0
        · simp [hj]
        · have hlt : lead j < lead i :=
            lt_of_le_of_ne (hle j hj) (fun h => hji (hinj h))
          simp [htop j _ hlt]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have h2 : ∀ q, lead i < q → r q = 0 := by
      intro q hq
      rw [← hc, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : c j = 0
      · simp [hj]
      · simp [htop j q (lt_of_le_of_lt (hle j hj) hq)]
    rcases lt_trichotomy (lead i) q₀ with h | h | h
    · have h3 := h2 q₀ h
      rw [hr] at h3
      exact one_ne_zero h3
    · exact hq₀ i h
    · have h3 := hrtop _ h
      rw [h1] at h3
      exact one_ne_zero h3
  · have h0 : r = 0 := by
      rw [← hc]
      apply Finset.sum_eq_zero
      intro j _
      have hj : c j = 0 := by
        by_contra hj
        exact hne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      rw [hj, zero_smul]
    rw [h0] at hr
    exact zero_ne_one hr

/-- **C1-R5, `candidate` (`fast.cpp:77–93`).**  The reduction replaces the tested vector `w`
by `r = w + (stored vectors)`, so `w + r` is in the span.  It stops either with `r = 0`
(then `w` is in the span: not reported) or with an `r` whose highest set bit has no stored
vector (then `w` is not in the span: reported).  Not proved here: that the loops at
`fast.cpp:66–74` and `:79–92` maintain these invariants and terminate. -/
theorem candidate_correct (b : ι → Q → ZMod 2) (lead : ι → Q)
    (hlead : ∀ i, b i (lead i) = 1) (htop : ∀ i q, lead i < q → b i q = 0)
    (hinj : Function.Injective lead) {w r : Q → ZMod 2}
    (hwr : w + r ∈ Submodule.span (ZMod 2) (Set.range b)) :
    (r = 0 → w ∈ Submodule.span (ZMod 2) (Set.range b)) ∧
      (∀ q₀, r q₀ = 1 → (∀ q, q₀ < q → r q = 0) → (∀ i, lead i ≠ q₀) →
        w ∉ Submodule.span (ZMod 2) (Set.range b)) := by
  constructor
  · intro h
    rw [h, add_zero] at hwr
    exact hwr
  · intro q₀ hr hrtop hq₀ hw
    exact notMem_span_of_top_notMem_lead b lead hlead htop hinj hr hrtop hq₀
      ((Submodule.add_mem_iff_right _ hw).1 hwr)

end Echelon

/-! ## 11. Symmetries from row permutations (C1-R8, first sentence)

`prep.py:50–51` checks that the fibre shift maps the set of stabilizer rows into itself, and
the syndrome rows are shift-invariant by C1-R1.  The lemmas below turn "the permutation maps
every row to a row" into the hypothesis `Sector.IsAut` of the shared symmetry lemmas.  They
are not specific to this code. -/

section RowSymmetry

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem permute_indicator (σ : Equiv.Perm Q) (s : Finset Q) :
    permute σ (indicator s) = indicator (s.map σ.toEmbedding) := by
  funext q
  unfold permute indicator
  have h : σ.symm q ∈ s ↔ q ∈ s.map σ.toEmbedding := by
    rw [Finset.mem_map_equiv]
  simp only [h]

theorem parityOn_permute (σ : Equiv.Perm Q) (s : Finset Q) (v : Q → ZMod 2) :
    parityOn (s.map σ.toEmbedding) (permute σ v) = parityOn s v := by
  unfold parityOn
  rw [Finset.sum_map]
  simp

omit [Fintype Q] in
/-- An injective map of the finite set of rows into itself is onto ("an injective self-map
of a finite set", proof of C1-R8). -/
theorem rows_surjective {ι : Type*} [Fintype ι] (σ : Equiv.Perm Q) (H : ι → Finset Q)
    (hrows : ∀ i, ∃ j, (H i).map σ.toEmbedding = H j) :
    ∀ j, ∃ i, (H i).map σ.toEmbedding = H j := by
  classical
  have hsub : (Finset.univ.image H).image (fun X => X.map σ.toEmbedding)
      ⊆ Finset.univ.image H := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨j, hj⟩ := hrows i
    rw [hj]
    exact Finset.mem_image_of_mem H (Finset.mem_univ j)
  have hcard : ((Finset.univ.image H).image (fun X => X.map σ.toEmbedding)).card
      = (Finset.univ.image H).card :=
    Finset.card_image_of_injective _ (Finset.map_injective _)
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro j
  have hj : H j ∈ (Finset.univ.image H).image (fun X => X.map σ.toEmbedding) := by
    rw [heq]
    exact Finset.mem_image_of_mem H (Finset.mem_univ j)
  obtain ⟨X, hX, hXj⟩ := Finset.mem_image.1 hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hX
  exact ⟨i, hXj⟩

/-- A qubit permutation that maps every syndrome row to a syndrome row preserves zero
syndrome. -/
theorem mem_kerOf_permute_iff {ι : Type*} [Fintype ι] (σ : Equiv.Perm Q) (H : ι → Finset Q)
    (hrows : ∀ i, ∃ j, (H i).map σ.toEmbedding = H j) (v : Q → ZMod 2) :
    permute σ v ∈ kerOf H ↔ v ∈ kerOf H := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := hrows i
    have h1 := h j
    rw [← hj, parityOn_permute] at h1
    exact h1
  · intro h j
    obtain ⟨i, hi⟩ := rows_surjective σ H hrows j
    show parityOn (H j) (permute σ v) = 0
    rw [← hi, parityOn_permute]
    exact h i

omit [Fintype Q] in
theorem permute_mem_rowSpace {ι : Type*} (σ : Equiv.Perm Q) (H : ι → Finset Q)
    (hrows : ∀ i, ∃ j, (H i).map σ.toEmbedding = H j) {v : Q → ZMod 2}
    (hv : v ∈ rowSpace H) : permute σ v ∈ rowSpace H := by
  have hv' : v ∈ Submodule.span (ZMod 2) (Set.range fun i => indicator (H i)) := hv
  refine Submodule.span_induction (p := fun x _ => permute σ x ∈ rowSpace H) ?_ ?_ ?_ ?_ hv'
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hrows i
    show permute σ (indicator (H i)) ∈ rowSpace H
    rw [permute_indicator, hj]
    exact Submodule.subset_span ⟨j, rfl⟩
  · have h : permute σ (0 : Q → ZMod 2) = 0 := rfl
    show permute σ (0 : Q → ZMod 2) ∈ rowSpace H
    rw [h]
    exact (rowSpace H).zero_mem
  · intro x y _ _ hx hy
    have h : permute σ (x + y) = permute σ x + permute σ y := rfl
    show permute σ (x + y) ∈ rowSpace H
    rw [h]
    exact (rowSpace H).add_mem hx hy
  · intro a x _ hx
    have h : permute σ (a • x) = a • permute σ x := rfl
    show permute σ (a • x) ∈ rowSpace H
    rw [h]
    exact (rowSpace H).smul_mem a hx

/-- A qubit permutation that maps every stabilizer row to a stabilizer row preserves the
stabilizer space. -/
theorem mem_rowSpace_permute_iff {ι : Type*} [Fintype ι] (σ : Equiv.Perm Q)
    (H : ι → Finset Q) (hrows : ∀ i, ∃ j, (H i).map σ.toEmbedding = H j) (v : Q → ZMod 2) :
    permute σ v ∈ rowSpace H ↔ v ∈ rowSpace H := by
  constructor
  · intro h
    have hrows' : ∀ i, ∃ j, (H i).map σ.symm.toEmbedding = H j := by
      intro i
      obtain ⟨j, hj⟩ := rows_surjective σ H hrows i
      refine ⟨j, ?_⟩
      rw [← hj]
      ext q
      simp [Finset.mem_map_equiv]
    have h1 := permute_mem_rowSpace σ.symm H hrows' h
    rw [permute_symm_permute] at h1
    exact h1
  · exact permute_mem_rowSpace σ H hrows

/-- **C1-R8, symmetry.**  If a qubit permutation maps every syndrome row to a syndrome row
and every stabilizer row to a stabilizer row (the test of `prep.py:50–51` for the
stabilizer side), it is a symmetry of the sector in the sense of the shared `Sector.IsAut`;
so it maps minimum-weight logicals to minimum-weight logicals (`Sector.IsCostMin.permute`). -/
theorem isAut_of_rows {ι κ : Type*} [Fintype ι] [Fintype κ] (hx : ι → Finset Q)
    (hz : κ → Finset Q) (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0)
    (σ : Equiv.Perm Q) (hσx : ∀ i, ∃ j, (hx i).map σ.toEmbedding = hx j)
    (hσz : ∀ k, ∃ k', (hz k).map σ.toEmbedding = hz k') :
    (Sector.ofChecks hx hz comm).IsAut σ :=
  ⟨mem_kerOf_permute_iff σ hx hσx, mem_rowSpace_permute_iff σ hz hσz⟩

end RowSymmetry

/-! ## 12. The anchor composed with minimality (C1-R8 + C1-R10, case A of section 5) -/

section AnchorCompose

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [LinearOrder I] {L : ℕ}
  [NeZero L]

/-- The fibre shift `σ^k` on (slice, position) coordinates: it shifts the fibre of the
position and keeps slice and block (C1-R8). -/
def shiftPerm (k : ZMod L) : Equiv.Perm (A × (I × ZMod L)) where
  toFun e := (e.1, shiftPos k e.2)
  invFun e := (e.1, shiftPos (-k) e.2)
  left_inv e := by simp [shiftPos]
  right_inv e := by simp [shiftPos]

omit [Fintype A] [Fintype I] [LinearOrder I] [NeZero L] [DecidableEq A] in
/-- A permutation whose inverse is the composite of the inverses of two symmetries is a
symmetry. -/
theorem isAut_of_symm_comp {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q}
    {σ τ ρ : Equiv.Perm Q} (hσ : C.IsAut σ) (hτ : C.IsAut τ)
    (h : ∀ q, ρ.symm q = τ.symm (σ.symm q)) : C.IsAut ρ := by
  have hp : ∀ v : Q → ZMod 2, permute ρ v = permute σ (permute τ v) := by
    intro v
    funext q
    show v (ρ.symm q) = v (τ.symm (σ.symm q))
    rw [h]
  exact ⟨fun v => by rw [hp, hσ.K, hτ.K], fun v => by rw [hp, hσ.S, hτ.S]⟩

omit [LinearOrder I] in
/-- **C1-R8: from the step to its multiples.**  `prep.py:50–51` tests the shift by `s` only.
If the shift by `s` is a symmetry of the sector, so is the shift by every multiple `j * s`
(the hypothesis `haut` of the composition theorems below). -/
theorem shiftPerm_isAut_mul [DecidableEq I] {C : Sector (A × (I × ZMod L))} {s : ℕ}
    (h1 : C.IsAut (shiftPerm ((s : ℕ) : ZMod L))) :
    ∀ j : ℕ, C.IsAut (shiftPerm ((j * s : ℕ) : ZMod L)) := by
  intro j
  induction j with
  | zero =>
    have h0 : ((0 * s : ℕ) : ZMod L) = 0 := by rw [Nat.zero_mul, Nat.cast_zero]
    rw [h0]
    have hp : ∀ v : A × (I × ZMod L) → ZMod 2, permute (shiftPerm (0 : ZMod L)) v = v := by
      intro v
      funext q
      show v (q.1, (q.2.1, q.2.2 + -0)) = v q
      rw [neg_zero, add_zero]
    exact ⟨fun v => by rw [hp], fun v => by rw [hp]⟩
  | succ j ih =>
    have hc : (((j + 1) * s : ℕ) : ZMod L) = ((j * s : ℕ) : ZMod L) + ((s : ℕ) : ZMod L) := by
      rw [Nat.succ_mul, Nat.cast_add]
    rw [hc]
    refine isAut_of_symm_comp h1 ih (fun q => ?_)
    show (q.1, (q.2.1, q.2.2 + -(((j * s : ℕ) : ZMod L) + ((s : ℕ) : ZMod L))))
      = (q.1, (q.2.1, q.2.2 + -((s : ℕ) : ZMod L) + -((j * s : ℕ) : ZMod L)))
    rw [neg_add, add_assoc, add_comm (-((j * s : ℕ) : ZMod L))]

/-- The least position of the support has fibre `< s`. -/
def Anchored (s : ℕ) (S : Finset (A × (I × ZMod L))) : Prop :=
  ∀ m ∈ S.image Prod.snd, (∀ x ∈ S.image Prod.snd, posKey m ≤ posKey x) → m.2.val < s

omit [Fintype A] [Fintype I] [DecidableEq A] [NeZero L] in
/-- Shifting a set of edges so that the least shifted position has fibre `< s` makes it
anchored. -/
theorem anchored_map_shift {s : ℕ} {S : Finset (A × (I × ZMod L))} {k : ZMod L}
    {m : I × ZMod L} (hm : m ∈ (S.image Prod.snd).image (shiftPos k)) (hlt : m.2.val < s)
    (hmin : ∀ x ∈ (S.image Prod.snd).image (shiftPos k), posKey m ≤ posKey x) :
    Anchored s (S.map (shiftPerm k).toEmbedding) := by
  have himg : (S.map (shiftPerm k).toEmbedding).image Prod.snd
      = (S.image Prod.snd).image (shiftPos k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨e.2, ⟨e, he, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
  intro m' hm' hmin'
  rw [himg] at hm' hmin'
  have h3 : posKey m' = posKey m := le_antisymm (hmin' m hm) (hmin m' hm')
  have h4 : (m'.1, m'.2.val) = (m.1, m.2.val) := toLex.injective h3
  have h5 : m'.2.val = m.2.val := congrArg Prod.snd h4
  rw [h5]
  exact hlt

omit [LinearOrder I] in
/-- A fibre shift does not change which slices are occupied. -/
theorem image_fst_supp_permute_shift [DecidableEq I] (k : ZMod L)
    (w : A × (I × ZMod L) → ZMod 2) :
    (supp (permute (shiftPerm k) w)).image Prod.fst = (supp w).image Prod.fst := by
  rw [supp_permute]
  ext a
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩

/-- **C1-R8 + C1-R10: the anchor and minimality compose (case A of section 5).**  If every
shift by a multiple of `s` is a symmetry of the sector, every minimum-weight logical `w₀`
has a shift that is again a minimum-weight logical (of the same weight, `wt_permute`, and
on the same slices, `image_fst_supp_permute_shift`) and whose least position has fibre
`< s`.  So the two-slice search may assume at the same time "minimum weight" (C1-R6) and
"root with fibre `< rootStep`" (`fast.cpp:299–302`). -/
theorem exists_shift_anchored {C : Sector (A × (I × ZMod L))} {s : ℕ} (hs : s ∣ L)
    (haut : ∀ j : ℕ, C.IsAut (shiftPerm ((j * s : ℕ) : ZMod L)))
    {w₀ : A × (I × ZMod L) → ZMod 2} (hw₀ : C.IsMinLogical w₀) :
    ∃ j : ℕ, C.IsMinLogical (permute (shiftPerm ((j * s : ℕ) : ZMod L)) w₀) ∧
      Anchored s (supp (permute (shiftPerm ((j * s : ℕ) : ZMod L)) w₀)) := by
  have hne : (supp w₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hw₀.1.ne_zero (eq_zero_of_supp_eq_empty h0)
  obtain ⟨j, m, hm, hlt, hmin⟩ := cyclic_anchor hs ((supp w₀).image Prod.snd) (hne.image _)
  refine ⟨j, Sector.IsCostMin.permute (cost := wt) (haut j) (wt_permute _) hw₀, ?_⟩
  rw [supp_permute]
  exact anchored_map_shift hm hlt hmin

/-- Existence form: if a logical of weight `≤ W` exists, there is a minimum-weight logical
of weight `≤ W` whose least position has fibre `< s`. -/
theorem exists_anchored_minLogical {C : Sector (A × (I × ZMod L))} {s : ℕ} (hs : s ∣ L)
    (haut : ∀ j : ℕ, C.IsAut (shiftPerm ((j * s : ℕ) : ZMod L))) {W : ℕ}
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsMinLogical v ∧ wt v ≤ W ∧ Anchored s (supp v) := by
  obtain ⟨w', hw', hw'W⟩ := h
  obtain ⟨w₀, hw₀⟩ := Sector.exists_isCostMin (C := C)
    (wt : (A × (I × ZMod L) → ZMod 2) → ℕ) ⟨w', hw'⟩
  have hmin₀ : C.IsMinLogical w₀ := hw₀
  obtain ⟨j, h1, h2⟩ := exists_shift_anchored hs haut hmin₀
  exact ⟨_, h1, by rw [wt_permute]; exact (hmin₀.2 w' hw').trans hw'W, h2⟩

end AnchorCompose

/-! ## 13. From the lifted grid to slice coordinates (C1-R2, given C1-R1)

Base points `A × B × C` (the image of `κ`), fibre group `G` (`Z_L`), offsets
`o₀ o₁ o₂ : A × B × C → G`.  C1-R1 (checked by `prep.py` on the input) says that the
syndrome rows are the lifted lines `liftedRows o₀ o₁ o₂`. -/

section LiftedGrid

variable {A B C G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq G] [AddCommGroup G]

/-- The lifted lines `ℓ(s) = {(x, s + o_i x) : x ∈ ℓ}`: 0-lines (first coordinate free)
indexed by a position `((b, c), s)`, 2-lines (third coordinate free) indexed by
`(a, (b, s))`, 1-lines (second coordinate free) indexed by `(a, (c, s))`. -/
def liftedRows (o₀ o₁ o₂ : A × B × C → G) :
    ((B × C) × G) ⊕ (A × (B × G)) ⊕ (A × (C × G)) → Finset ((A × B × C) × G)
  | Sum.inl p => univ.filter fun q => q.1.2 = p.1 ∧ q.2 = p.2 + o₀ q.1
  | Sum.inr (Sum.inl y) =>
      univ.filter fun q => q.1.1 = y.1 ∧ q.1.2.1 = y.2.1 ∧ q.2 = y.2.2 + o₂ q.1
  | Sum.inr (Sum.inr y) =>
      univ.filter fun q => q.1.1 = y.1 ∧ q.1.2.2 = y.2.1 ∧ q.2 = y.2.2 + o₁ q.1

omit [Fintype A] [Fintype B] [Fintype C] [Fintype G] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq G] in
/-- **C1-R2 (1).**  `e(a, p)`: the qubit of the position row `p = ((b, c), t)` in slice `a`
(`grid[a][p].q`).  It is a bijection between (slice, position) pairs and qubits. -/
def gridEquiv (o₀ : A × B × C → G) : A × ((B × C) × G) ≃ (A × B × C) × G where
  toFun x := ((x.1, x.2.1), x.2.2 + o₀ (x.1, x.2.1))
  invFun q := (q.1.1, (q.1.2, q.2 - o₀ q.1))
  left_inv x := by simp
  right_inv q := by simp

/-- `u(a, p)`: the 2-line row through the qubit `e(a, p)` (`grid[a][p].u`). -/
def gridU (o₀ o₂ : A × B × C → G) (a : A) (p : (B × C) × G) : B × G :=
  (p.1.1, p.2 + o₀ (a, p.1) - o₂ (a, p.1))

/-- `v(a, p)`: the 1-line row through the qubit `e(a, p)` (`grid[a][p].v`). -/
def gridV (o₀ o₁ : A × B × C → G) (a : A) (p : (B × C) × G) : C × G :=
  (p.1.2, p.2 + o₀ (a, p.1) - o₁ (a, p.1))

/-- **C1-R2 (2), (3).**  In slice coordinates the lifted lines are exactly the position rows
and the vertex rows of the slice graphs: row for row, `e(x)` lies on a lifted line iff `x`
lies on the corresponding row of `gridChecks`. -/
theorem gridEquiv_mem_liftedRows_iff (o₀ o₁ o₂ : A × B × C → G)
    (i : ((B × C) × G) ⊕ (A × (B × G)) ⊕ (A × (C × G))) (x : A × ((B × C) × G)) :
    gridEquiv o₀ x ∈ liftedRows o₀ o₁ o₂ i ↔
      x ∈ gridChecks (gridU o₀ o₂) (gridV o₀ o₁) i := by
  obtain ⟨a, ⟨b, c⟩, t⟩ := x
  rcases i with ⟨⟨b', c'⟩, s⟩ | ⟨a', b', s⟩ | ⟨a', c', s⟩
  · simp [liftedRows, gridChecks, gridEquiv]
  · simp [liftedRows, gridChecks, gridEquiv, vtx, gridU, sub_eq_iff_eq_add]
  · simp [liftedRows, gridChecks, gridEquiv, vtx, gridV, sub_eq_iff_eq_add]

theorem parityOn_comp_equiv {Q Q' : Type*} [Fintype Q] [Fintype Q'] [DecidableEq Q]
    [DecidableEq Q'] (e : Q' ≃ Q) (s : Finset Q) (s' : Finset Q')
    (h : ∀ x, e x ∈ s ↔ x ∈ s') (w : Q → ZMod 2) :
    parityOn s w = parityOn s' (fun x => w (e x)) := by
  unfold parityOn
  exact (Finset.sum_equiv e (fun x => (h x).symm) (fun x _ => rfl)).symm

/-- **C1-R2 (2), (3) + C1-R3.**  A vector has zero syndrome for the lifted lines iff, read
in slice coordinates, it has zero syndrome for `gridChecks`, i.e. (by `mem_kerOf_gridChecks`)
iff it satisfies (P) and (G). -/
theorem mem_kerOf_liftedRows_iff (o₀ o₁ o₂ : A × B × C → G) (w : (A × B × C) × G → ZMod 2) :
    w ∈ kerOf (liftedRows o₀ o₁ o₂) ↔
      (fun x => w (gridEquiv o₀ x)) ∈ kerOf (gridChecks (gridU o₀ o₂) (gridV o₀ o₁)) := by
  constructor
  · intro h i
    show parityOn (gridChecks (gridU o₀ o₂) (gridV o₀ o₁) i) (fun x => w (gridEquiv o₀ x)) = 0
    rw [← parityOn_comp_equiv (gridEquiv o₀) _ _ (gridEquiv_mem_liftedRows_iff o₀ o₁ o₂ i)]
    exact h i
  · intro h i
    show parityOn (liftedRows o₀ o₁ o₂ i) w = 0
    rw [parityOn_comp_equiv (gridEquiv o₀) _ _ (gridEquiv_mem_liftedRows_iff o₀ o₁ o₂ i)]
    exact h i

omit [Fintype A] [Fintype B] [Fintype C] [Fintype G] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq G] in
/-- **C1-R2 (4), no multiple edges.**  Two positions with the same `u`- and `v`-vertex in a
slice are equal: every slice graph is simple. -/
theorem grid_simple (o₀ o₁ o₂ : A × B × C → G) (a : A) (p q : (B × C) × G)
    (hu : gridU o₀ o₂ a p = gridU o₀ o₂ a q) (hv : gridV o₀ o₁ a p = gridV o₀ o₁ a q) :
    p = q := by
  obtain ⟨⟨b, c⟩, t⟩ := p
  obtain ⟨⟨b', c'⟩, t'⟩ := q
  simp only [gridU, gridV, Prod.mk.injEq] at hu hv
  obtain ⟨rfl, hu⟩ := hu
  obtain ⟨rfl, hv⟩ := hv
  have ht : t = t' := by simpa using hu
  rw [ht]

omit [Fintype A] [DecidableEq A] [DecidableEq C] in
/-- **C1-R2 (4), regularity on the `U` side.**  Every `U`-vertex of a slice graph has exactly
`|C|` incident positions (8 for the program; this is what `opts[8]`, `inc[a][v][8]` rely
on). -/
theorem card_gridU_fibre (o₀ o₂ : A × B × C → G) (a : A) (b : B) (s : G) :
    (univ.filter fun p : (B × C) × G => gridU o₀ o₂ a p = (b, s)).card = Fintype.card C := by
  classical
  have h : (univ.filter fun p : (B × C) × G => gridU o₀ o₂ a p = (b, s))
      = univ.image (fun c : C => ((b, c), s + o₂ (a, (b, c)) - o₀ (a, (b, c)))) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hp⟩
      have h1 : p.1.1 = b := congrArg Prod.fst hp
      have h2 : p.2 + o₀ (a, p.1) - o₂ (a, p.1) = s := congrArg Prod.snd hp
      refine ⟨p.1.2, Finset.mem_univ _, ?_⟩
      have h3 : (b, p.1.2) = p.1 := Prod.ext h1.symm rfl
      rw [h3]
      refine Prod.ext rfl ?_
      show s + o₂ (a, p.1) - o₀ (a, p.1) = p.2
      rw [← h2]
      abel
    · rintro ⟨c, -, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      show (b, s + o₂ (a, (b, c)) - o₀ (a, (b, c)) + o₀ (a, (b, c)) - o₂ (a, (b, c))) = (b, s)
      congr 1
      abel
  rw [h, Finset.card_image_of_injective, Finset.card_univ]
  intro c c' hcc
  exact (Prod.mk.inj (Prod.mk.inj hcc).1).2

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- **C1-R2 (4), regularity on the `V` side.**  Every `V`-vertex of a slice graph has exactly
`|B|` incident positions. -/
theorem card_gridV_fibre (o₀ o₁ : A × B × C → G) (a : A) (c : C) (s : G) :
    (univ.filter fun p : (B × C) × G => gridV o₀ o₁ a p = (c, s)).card = Fintype.card B := by
  classical
  have h : (univ.filter fun p : (B × C) × G => gridV o₀ o₁ a p = (c, s))
      = univ.image (fun b : B => ((b, c), s + o₁ (a, (b, c)) - o₀ (a, (b, c)))) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hp⟩
      have h1 : p.1.2 = c := congrArg Prod.fst hp
      have h2 : p.2 + o₀ (a, p.1) - o₁ (a, p.1) = s := congrArg Prod.snd hp
      refine ⟨p.1.1, Finset.mem_univ _, ?_⟩
      have h3 : (p.1.1, c) = p.1 := Prod.ext rfl h1.symm
      rw [h3]
      refine Prod.ext rfl ?_
      show s + o₁ (a, p.1) - o₀ (a, p.1) = p.2
      rw [← h2]
      abel
    · rintro ⟨b, -, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      show (c, s + o₁ (a, (b, c)) - o₀ (a, (b, c)) + o₀ (a, (b, c)) - o₁ (a, (b, c))) = (c, s)
      congr 1
      abel
  rw [h, Finset.card_image_of_injective, Finset.card_univ]
  intro b b' hbb
  exact (Prod.mk.inj (Prod.mk.inj hbb).1).1

omit [Fintype A] [Fintype B] [Fintype C] [Fintype G] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq G] in
/-- The fibre shift `σ^k : (x, h) ↦ (x, h + k)` on qubits (section 2 of the catalogue). -/
def fibreShift (k : G) : Equiv.Perm ((A × B × C) × G) where
  toFun q := (q.1, q.2 + k)
  invFun q := (q.1, q.2 - k)
  left_inv q := by simp
  right_inv q := by simp

/-- **C1-R8, syndrome side.**  The fibre shift maps the lifted line `ℓ(s)` to `ℓ(s + k)`: it
permutes the syndrome rows, whatever the offsets are. -/
theorem liftedRows_fibreShift (o₀ o₁ o₂ : A × B × C → G) (k : G)
    (i : ((B × C) × G) ⊕ (A × (B × G)) ⊕ (A × (C × G))) :
    ∃ j, (liftedRows o₀ o₁ o₂ i).map (fibreShift k).toEmbedding = liftedRows o₀ o₁ o₂ j := by
  have hsymm : ∀ q : (A × B × C) × G, (fibreShift k).symm q = (q.1, q.2 - k) := fun _ => rfl
  have key : ∀ (q : (A × B × C) × G) (s o : G), q.2 - k = s + o ↔ q.2 = s + k + o := by
    intro q s o
    rw [sub_eq_iff_eq_add, add_right_comm]
  rcases i with ⟨p, s⟩ | ⟨a, b, s⟩ | ⟨a, c, s⟩
  · refine ⟨Sum.inl (p, s + k), ?_⟩
    ext q
    rw [Finset.mem_map_equiv, hsymm]
    simp only [liftedRows, Finset.mem_filter, Finset.mem_univ, true_and, key]
  · refine ⟨Sum.inr (Sum.inl (a, b, s + k)), ?_⟩
    ext q
    rw [Finset.mem_map_equiv, hsymm]
    simp only [liftedRows, Finset.mem_filter, Finset.mem_univ, true_and, key]
  · refine ⟨Sum.inr (Sum.inr (a, c, s + k)), ?_⟩
    ext q
    rw [Finset.mem_map_equiv, hsymm]
    simp only [liftedRows, Finset.mem_filter, Finset.mem_univ, true_and, key]

/-- **C1-R8, first sentence.**  For a code whose syndrome rows are the lifted lines, a fibre
shift that maps every stabilizer row to a stabilizer row (hypothesis `hσz`, the runtime
check of `prep.py:50–51`) is a symmetry of the sector: it preserves zero syndrome, the
stabilizer space, and (shared `wt_permute`) the weight. -/
theorem fibreShift_isAut {κ : Type*} [Fintype κ] (o₀ o₁ o₂ : A × B × C → G)
    (hz : κ → Finset ((A × B × C) × G))
    (comm : ∀ i k, parityOn (liftedRows o₀ o₁ o₂ i) (indicator (hz k)) = 0) (k : G)
    (hσz : ∀ r, ∃ r', (hz r).map (fibreShift k).toEmbedding = hz r') :
    (Sector.ofChecks (liftedRows o₀ o₁ o₂) hz comm).IsAut (fibreShift k) :=
  isAut_of_rows _ _ comm _ (liftedRows_fibreShift o₀ o₁ o₂ k) hσz

omit [Fintype A] [Fintype B] [Fintype C] [Fintype G] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq G] in
/-- **C1-R8, slice coordinates.**  The fibre shift acts on (slice, position) pairs by
shifting the fibre of the position: `σ^k e(a, ((b,c), t)) = e(a, ((b,c), t + k))`. -/
theorem fibreShift_gridEquiv (o₀ : A × B × C → G) (k : G) (a : A) (bc : B × C) (t : G) :
    fibreShift k (gridEquiv o₀ (a, (bc, t))) = gridEquiv o₀ (a, (bc, t + k)) := by
  show ((a, bc), t + o₀ (a, bc) + k) = ((a, bc), t + k + o₀ (a, bc))
  rw [add_right_comm]

end LiftedGrid

/-! ## 14. C1-R16 assembled -/

section NextCycle

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- **C1-R16 (continue through an odd position with the cycle of the decomposition that
contains it).**  Invariant I_B: `T = D'.biUnion id`, `D' ⊆ D`, `S = D.biUnion id` with the
parts of `D` pairwise disjoint; `S` satisfies the position checks.  For every odd position
`p` of `T` there is a slice `a` with `(a, p) ∈ S \ T`, and the part `C ∈ D` through `(a, p)`
is not yet placed, is disjoint from `T`, and `T ∪ C` satisfies I_B again.  (`|C| ≥ k` holds
by the definition of `k`; that `O(T) ≠ ∅` when `T ≠ S` is `oddPos_nonempty_of_proper`.) -/
theorem exists_next_cycle {D D' : Finset (Finset (A × P))}
    (hdisj : (D : Set (Finset (A × P))).PairwiseDisjoint id) (hD' : D' ⊆ D)
    (hS : PosEven (D.biUnion id)) {p : P} (hp : p ∈ oddPos (D'.biUnion id)) :
    ∃ a C, C ∈ D ∧ C ∉ D' ∧ (a, p) ∈ C ∧ (a, p) ∉ D'.biUnion id ∧
      Disjoint (D'.biUnion id) C ∧ D'.biUnion id ∪ C = (insert C D').biUnion id ∧
      insert C D' ⊆ D := by
  obtain ⟨a, haS, haT⟩ := exists_residual_edge hS
    (Finset.biUnion_subset_biUnion_of_subset_left _ hD') hp
  obtain ⟨C, hC, hCD', heC, h1, h2, h3⟩ := exists_next_part hdisj hD' haS haT
  exact ⟨a, C, hC, hCD', heC, haT, h1, h2, h3⟩

end NextCycle

/-! ## 15. The anchor composed with the cycle decomposition (C1-R14 (c), case B of
section 5 of the catalogue) -/

section FibMap

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
/-- A permutation of the edges that preserves the relation "same vertex" preserves
evenness. -/
theorem fibEven_map (f : α → β) (σ : Equiv.Perm α)
    (hσ : ∀ e e', f (σ e) = f (σ e') ↔ f e = f e') {X : Finset α} (hX : FibEven f X) :
    FibEven f (X.map σ.toEmbedding) := by
  intro y
  by_cases h : ∃ e ∈ X, f (σ e) = y
  · obtain ⟨e₀, he₀, rfl⟩ := h
    have h1 : (X.map σ.toEmbedding).filter (fun x => f x = f (σ e₀))
        = (X.filter (fun e => f e = f e₀)).map σ.toEmbedding := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hfe⟩
        exact ⟨e, ⟨he, (hσ e e₀).1 hfe⟩, rfl⟩
      · rintro ⟨e, ⟨he, hfe⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, (hσ e e₀).2 hfe⟩
    unfold fib
    rw [h1, Finset.card_map]
    exact hX (f e₀)
  · have h1 : (X.map σ.toEmbedding).filter (fun x => f x = y) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hx1
      exact h ⟨e, he, hx2⟩
    unfold fib
    rw [h1]
    simp

omit [DecidableEq α] in
/-- The same as an equivalence. -/
theorem fibEven_map_iff (f : α → β) (σ : Equiv.Perm α)
    (hσ : ∀ e e', f (σ e) = f (σ e') ↔ f e = f e') (X : Finset α) :
    FibEven f (X.map σ.toEmbedding) ↔ FibEven f X := by
  constructor
  · intro h
    have hσ' : ∀ e e', f (σ.symm e) = f (σ.symm e') ↔ f e = f e' := by
      intro e e'
      have h1 := hσ (σ.symm e) (σ.symm e')
      simp only [Equiv.apply_symm_apply] at h1
      exact h1.symm
    have h2 := fibEven_map f σ.symm hσ' h
    have h3 : (X.map σ.toEmbedding).map σ.symm.toEmbedding = X := by
      ext x
      simp [Finset.mem_map_equiv]
    rw [h3] at h2
    exact h2
  · exact fibEven_map f σ hσ

end FibMap

section CaseBCompose

variable {A P U V : Type*} [DecidableEq A] [DecidableEq P] [DecidableEq U] [DecidableEq V]

omit [DecidableEq P] in
/-- A permutation of the edges that preserves "same `U`-vertex" and "same `V`-vertex" (an
automorphism of the union of the slice graphs) maps circuits to circuits. -/
theorem IsSliceCircuit.map {u : A → P → U} {v : A → P → V} (σ : Equiv.Perm (A × P))
    (hu : ∀ e e', vtx u (σ e) = vtx u (σ e') ↔ vtx u e = vtx u e')
    (hv : ∀ e e', vtx v (σ e) = vtx v (σ e') ↔ vtx v e = vtx v e') {C : Finset (A × P)}
    (hC : IsSliceCircuit u v C) : IsSliceCircuit u v (C.map σ.toEmbedding) := by
  have hu' : ∀ e e', vtx u (σ.symm e) = vtx u (σ.symm e') ↔ vtx u e = vtx u e' := by
    intro e e'
    have h := hu (σ.symm e) (σ.symm e')
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have hv' : ∀ e e', vtx v (σ.symm e) = vtx v (σ.symm e') ↔ vtx v e = vtx v e' := by
    intro e e'
    have h := hv (σ.symm e) (σ.symm e')
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨hne, hev, hmin⟩ := hC
  obtain ⟨heu, hev'⟩ := (isEvenSet_bipartite_iff _ _ _).1 hev
  refine ⟨Finset.map_nonempty.2 hne,
    (isEvenSet_bipartite_iff _ _ _).2 ⟨fibEven_map _ σ hu heu, fibEven_map _ σ hv hev'⟩, ?_⟩
  intro Y hY hYne hYev
  obtain ⟨hYu, hYv⟩ := (isEvenSet_bipartite_iff _ _ _).1 hYev
  have h1 : Y.map σ.symm.toEmbedding ⊆ C := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 (hY hy)
    simpa using hc
  have h3 := hmin _ h1 (Finset.map_nonempty.2 hYne)
    ((isEvenSet_bipartite_iff _ _ _).2
      ⟨fibEven_map _ σ.symm hu' hYu, fibEven_map _ σ.symm hv' hYv⟩)
  rw [← h3]
  ext x
  simp [Finset.mem_map_equiv]

end CaseBCompose

section CaseBAnchor

variable {A I U V : Type*} [Fintype A] [DecidableEq A] [Fintype I] [LinearOrder I] {L : ℕ}
  [NeZero L] [DecidableEq U] [DecidableEq V]

/-- **C1-R14 (c): the shift, the decomposition and its shortest cycle compose with
minimality (case B of section 5).**  Hypotheses: every zero-syndrome operator is even at all
vertices of the slice graphs (C1-R3 (G)); the slice graphs are simple (C1-R2 (4)); every
shift by a multiple of `s` is a symmetry of the sector (C1-R8) and preserves the relations
"same `U`-vertex", "same `V`-vertex" (it is an automorphism of every slice graph, C1-R8).
Then every minimum-weight logical `w₀` has a shift `w` that is again a minimum-weight
logical and comes with a decomposition `D` of `supp w` into circuits, each inside one slice
and of even length `≥ 4`, and a shortest circuit `C₀ ∈ D` whose least position has fibre
`< s` — the configuration that `Cycles::root` (`fast.cpp:282–286, 314–315`) starts from. -/
theorem exists_shift_anchored_decomposition {C : Sector (A × (I × ZMod L))}
    (u : A → I × ZMod L → U) (v : A → I × ZMod L → V)
    (hsimple : ∀ a p q, u a p = u a q → v a p = v a q → p = q)
    (hK : ∀ w ∈ C.K, FibEven (vtx u) (supp w) ∧ FibEven (vtx v) (supp w))
    {s : ℕ} (hs : s ∣ L)
    (haut : ∀ j : ℕ, C.IsAut (shiftPerm ((j * s : ℕ) : ZMod L)))
    (hu : ∀ (j : ℕ) (e e' : A × (I × ZMod L)),
      vtx u (shiftPerm ((j * s : ℕ) : ZMod L) e) = vtx u (shiftPerm ((j * s : ℕ) : ZMod L) e')
        ↔ vtx u e = vtx u e')
    (hv : ∀ (j : ℕ) (e e' : A × (I × ZMod L)),
      vtx v (shiftPerm ((j * s : ℕ) : ZMod L) e) = vtx v (shiftPerm ((j * s : ℕ) : ZMod L) e')
        ↔ vtx v e = vtx v e')
    {w₀ : A × (I × ZMod L) → ZMod 2} (hw₀ : C.IsMinLogical w₀) :
    ∃ (j : ℕ) (D : Finset (Finset (A × (I × ZMod L)))) (C₀ : Finset (A × (I × ZMod L))),
      C.IsMinLogical (permute (shiftPerm ((j * s : ℕ) : ZMod L)) w₀) ∧
      (D : Set (Finset (A × (I × ZMod L)))).PairwiseDisjoint id ∧
      D.biUnion id = supp (permute (shiftPerm ((j * s : ℕ) : ZMod L)) w₀) ∧
      (∀ X ∈ D, IsSliceCircuit u v X ∧ (∃ a, ∀ e ∈ X, e.1 = a) ∧ 4 ≤ X.card ∧ Even X.card) ∧
      C₀ ∈ D ∧ (∀ X ∈ D, C₀.card ≤ X.card) ∧ Anchored s C₀ := by
  obtain ⟨heu, hev⟩ := hK w₀ hw₀.1.1
  obtain ⟨D₀, hD1, hD2, hD3⟩ := exists_cycle_decomposition u v hsimple heu hev
  have hne : (supp w₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hw₀.1.ne_zero (eq_zero_of_supp_eq_empty h0)
  have hD₀ne : D₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.biUnion_empty] at hD2
    exact hne.ne_empty hD2.symm
  obtain ⟨X₀, hX₀, hX₀min⟩ := D₀.exists_min_image (fun X => X.card) hD₀ne
  have hX₀ne : X₀.Nonempty := (hD3 X₀ hX₀).1.1
  obtain ⟨j, m, hm, hlt, hmmin⟩ := cyclic_anchor hs (X₀.image Prod.snd) (hX₀ne.image _)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (A × (I × ZMod L)),
      σ = shiftPerm ((j * s : ℕ) : ZMod L) := ⟨_, rfl⟩
  have hσaut : C.IsAut σ := by rw [hσ]; exact haut j
  have hσu : ∀ e e', vtx u (σ e) = vtx u (σ e') ↔ vtx u e = vtx u e' := by
    rw [hσ]; exact hu j
  have hσv : ∀ e e', vtx v (σ e) = vtx v (σ e') ↔ vtx v e = vtx v e' := by
    rw [hσ]; exact hv j
  have hanch : Anchored s (X₀.map σ.toEmbedding) := by
    rw [hσ]
    exact anchored_map_shift hm hlt hmmin
  have hminσ : C.IsMinLogical (permute σ w₀) :=
    Sector.IsCostMin.permute (cost := wt) hσaut (wt_permute _) hw₀
  have hunion : (D₀.image (fun X => X.map σ.toEmbedding)).biUnion id
      = supp (permute σ w₀) := by
    rw [supp_permute, ← hD2]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_map, id]
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, hx⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨e, ⟨X, hX, he⟩, rfl⟩
    · rintro ⟨e, ⟨X, hX, he⟩, rfl⟩
      exact ⟨_, ⟨X, hX, rfl⟩, Finset.mem_map.2 ⟨e, he, rfl⟩⟩
  subst hσ
  refine ⟨j, D₀.image (fun X => X.map (shiftPerm ((j * s : ℕ) : ZMod L)).toEmbedding),
    X₀.map (shiftPerm ((j * s : ℕ) : ZMod L)).toEmbedding, hminσ, ?_, hunion, ?_,
    Finset.mem_image_of_mem _ hX₀, ?_, hanch⟩
  · intro Y₁ h₁ Y₂ h₂ hne12
    obtain ⟨X₁, hX₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₁)
    obtain ⟨X₂, hX₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₂)
    have hne' : X₁ ≠ X₂ := fun h => hne12 (by rw [h])
    have hd : Disjoint X₁ X₂ := hD1 (Finset.mem_coe.2 hX₁) (Finset.mem_coe.2 hX₂) hne'
    exact (Finset.disjoint_map _).2 hd
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨h1, _, h3, h4⟩ := hD3 X hX
    have hc := IsSliceCircuit.map _ hσu hσv h1
    refine ⟨hc, hc.one_slice, ?_, ?_⟩
    · rw [Finset.card_map]; exact h3
    · rw [Finset.card_map]; exact h4
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
    rw [Finset.card_map, Finset.card_map]
    exact hX₀min X hX

/-- **Section 5 of the catalogue: one representative for which every prune is valid.**
Hypotheses as in `exists_shift_anchored_decomposition`, plus condition (P) for
zero-syndrome operators.  If a logical of weight `≤ W` exists, then
* (case A, `DoubleLayer`) there is a minimum-weight logical of weight `≤ W` on exactly two
  slices whose least position has fibre `< s`, or
* (case B, `Cycles`) there is a minimum-weight logical `w` of weight `≤ W` on at least three
  slices with a decomposition `D` of `supp w` into circuits, each inside one slice and of
  even length `≥ 4`, and a shortest circuit `C₀` of length `≤ W / 3` whose least position
  has fibre `< s`.
What is *not* proved here is that the program, started from these configurations, reaches
the logical (that needs a model of the C++ search). -/
theorem exists_representative {C : Sector (A × (I × ZMod L))}
    (u : A → I × ZMod L → U) (v : A → I × ZMod L → V)
    (hsimple : ∀ a p q, u a p = u a q → v a p = v a q → p = q)
    (hK : ∀ w ∈ C.K, PosEven (supp w) ∧ FibEven (vtx u) (supp w) ∧ FibEven (vtx v) (supp w))
    {s : ℕ} (hs : s ∣ L)
    (haut : ∀ j : ℕ, C.IsAut (shiftPerm ((j * s : ℕ) : ZMod L)))
    (hu : ∀ (j : ℕ) (e e' : A × (I × ZMod L)),
      vtx u (shiftPerm ((j * s : ℕ) : ZMod L) e) = vtx u (shiftPerm ((j * s : ℕ) : ZMod L) e')
        ↔ vtx u e = vtx u e')
    (hv : ∀ (j : ℕ) (e e' : A × (I × ZMod L)),
      vtx v (shiftPerm ((j * s : ℕ) : ZMod L) e) = vtx v (shiftPerm ((j * s : ℕ) : ZMod L) e')
        ↔ vtx v e = vtx v e')
    {W : ℕ} (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    (∃ w, C.IsMinLogical w ∧ wt w ≤ W ∧ ((supp w).image Prod.fst).card = 2 ∧
      Anchored s (supp w)) ∨
    (∃ (w : A × (I × ZMod L) → ZMod 2) (D : Finset (Finset (A × (I × ZMod L))))
      (C₀ : Finset (A × (I × ZMod L))),
      C.IsMinLogical w ∧ wt w ≤ W ∧ 3 ≤ ((supp w).image Prod.fst).card ∧
      (D : Set (Finset (A × (I × ZMod L)))).PairwiseDisjoint id ∧ D.biUnion id = supp w ∧
      (∀ X ∈ D, IsSliceCircuit u v X ∧ (∃ a, ∀ e ∈ X, e.1 = a) ∧ 4 ≤ X.card ∧ Even X.card) ∧
      C₀ ∈ D ∧ (∀ X ∈ D, C₀.card ≤ X.card) ∧ C₀.card ≤ W / 3 ∧ Anchored s C₀) := by
  obtain ⟨w', hw', hw'W⟩ := h
  obtain ⟨w₀, hw₀'⟩ := Sector.exists_isCostMin (C := C)
    (wt : (A × (I × ZMod L) → ZMod 2) → ℕ) ⟨w', hw'⟩
  have hw₀ : C.IsMinLogical w₀ := hw₀'
  have hW₀ : wt w₀ ≤ W := (hw₀.2 w' hw').trans hw'W
  have hne : (supp w₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hw₀.1.ne_zero (eq_zero_of_supp_eq_empty h0)
  have h2 : 2 ≤ ((supp w₀).image Prod.fst).card := by
    obtain ⟨a, a', p, hne', h1, h2⟩ := exists_two_slices (hK w₀ hw₀.1.1).1 hne
    have h3 : 1 < ((supp w₀).image Prod.fst).card :=
      Finset.one_lt_card.2 ⟨a, Finset.mem_image.2 ⟨(a, p), h1, rfl⟩, a',
        Finset.mem_image.2 ⟨(a', p), h2, rfl⟩, hne'⟩
    omega
  by_cases hcase : ((supp w₀).image Prod.fst).card = 2
  · left
    obtain ⟨j, h1, h3⟩ := exists_shift_anchored hs haut hw₀
    refine ⟨_, h1, by rw [wt_permute]; exact hW₀, ?_, h3⟩
    rw [image_fst_supp_permute_shift]
    exact hcase
  · right
    obtain ⟨j, D, C₀, h1, hD1, hD2, hD3, hC₀, hC₀min, hanch⟩ :=
      exists_shift_anchored_decomposition u v hsimple
        (fun w hw => (hK w hw).2) hs haut hu hv hw₀
    have hW' : wt (permute (shiftPerm ((j * s : ℕ) : ZMod L)) w₀) ≤ W := by
      rw [wt_permute]; exact hW₀
    have h3 : 3 ≤ ((supp (permute (shiftPerm ((j * s : ℕ) : ZMod L)) w₀)).image
        Prod.fst).card := by
      rw [image_fst_supp_permute_shift]
      omega
    refine ⟨_, D, C₀, h1, hW', h3, hD1, hD2, hD3, hC₀, hC₀min, ?_, hanch⟩
    refine shortest_le_third hD1 (fun X hX => (hD3 X hX).2.1) ?_ ?_ hC₀min
    · rw [hD2]; exact h3
    · rw [hD2]; exact hW'

/-- **C1-R8 in slice coordinates.**  For the sector with syndrome rows `gridChecks u v`: a
shift that preserves "same `U`-vertex" and "same `V`-vertex" and maps every stabilizer row
to a stabilizer row is a symmetry of the sector.  Together with `mem_kerOf_gridChecks` this
discharges the hypotheses `hK` and `haut` of `exists_representative`; for the lifted grid
`hsimple`, `hu`, `hv` are `grid_simple`, `vtx_gridU_shift`, `vtx_gridV_shift`.  What remains
as a hypothesis on the input is: the stabilizer rows are shift-invariant (`prep.py:50–51`)
and `hx·hzᵀ = 0` (`comm`). -/
theorem shiftPerm_isAut_ofChecks {κ : Type*} [Fintype κ] (u : A → I × ZMod L → U)
    (v : A → I × ZMod L → V) (hz : κ → Finset (A × (I × ZMod L)))
    (comm : ∀ i r, parityOn (gridChecks u v i) (indicator (hz r)) = 0) (k : ZMod L)
    (hu : ∀ e e' : A × (I × ZMod L),
      vtx u (shiftPerm k e) = vtx u (shiftPerm k e') ↔ vtx u e = vtx u e')
    (hv : ∀ e e' : A × (I × ZMod L),
      vtx v (shiftPerm k e) = vtx v (shiftPerm k e') ↔ vtx v e = vtx v e')
    (hσz : ∀ r, ∃ r', (hz r).map (shiftPerm k).toEmbedding = hz r') :
    (Sector.ofChecks (gridChecks u v) hz comm).IsAut (shiftPerm k) := by
  have hp : ∀ e e' : A × (I × ZMod L),
      (shiftPerm k e).2 = (shiftPerm k e').2 ↔ e.2 = e'.2 := by
    rintro ⟨a, i, t⟩ ⟨a', i', t'⟩
    show (i, t + k) = (i', t' + k) ↔ (i, t) = (i', t')
    simp only [Prod.mk.injEq, add_left_inj]
  refine ⟨fun w => ?_, mem_rowSpace_permute_iff _ hz hσz⟩
  show permute (shiftPerm k) w ∈ kerOf (gridChecks u v) ↔ w ∈ kerOf (gridChecks u v)
  rw [mem_kerOf_gridChecks, mem_kerOf_gridChecks, supp_permute]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(fibEven_map_iff Prod.snd _ hp _).1 h1, (fibEven_map_iff _ _ hu _).1 h2,
      (fibEven_map_iff _ _ hv _).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(fibEven_map_iff Prod.snd _ hp _).2 h1, (fibEven_map_iff _ _ hu _).2 h2,
      (fibEven_map_iff _ _ hv _).2 h3⟩

end CaseBAnchor

/-! ## 16. The lifted grid satisfies the hypotheses of section 15 -/

section LiftedGridShift

variable {A B C : Type*} {L : ℕ}

/-- **C1-R8, "σ^s is an automorphism of every `G_a`".**  For the slice graphs of a lifted
grid, shifting the fibre of two positions does not change whether they share a `U`-vertex. -/
theorem vtx_gridU_shift (o₀ o₂ : A × B × C → ZMod L) (k : ZMod L)
    (e e' : A × ((B × C) × ZMod L)) :
    vtx (gridU o₀ o₂) (shiftPerm k e) = vtx (gridU o₀ o₂) (shiftPerm k e') ↔
      vtx (gridU o₀ o₂) e = vtx (gridU o₀ o₂) e' := by
  have key : ∀ t x y t' x' y' : ZMod L,
      t + k + x - y = t' + k + x' - y' ↔ t + x - y = t' + x' - y' := by
    intro t x y t' x' y'
    rw [show t + k + x - y = (t + x - y) + k by abel,
      show t' + k + x' - y' = (t' + x' - y') + k by abel, add_left_inj]
  obtain ⟨a, bc, t⟩ := e
  obtain ⟨a', bc', t'⟩ := e'
  show (a, (bc.1, t + k + o₀ (a, bc) - o₂ (a, bc)))
      = (a', (bc'.1, t' + k + o₀ (a', bc') - o₂ (a', bc'))) ↔
    (a, (bc.1, t + o₀ (a, bc) - o₂ (a, bc))) = (a', (bc'.1, t' + o₀ (a', bc') - o₂ (a', bc')))
  simp only [Prod.mk.injEq, key]

/-- The same for the `V`-vertices. -/
theorem vtx_gridV_shift (o₀ o₁ : A × B × C → ZMod L) (k : ZMod L)
    (e e' : A × ((B × C) × ZMod L)) :
    vtx (gridV o₀ o₁) (shiftPerm k e) = vtx (gridV o₀ o₁) (shiftPerm k e') ↔
      vtx (gridV o₀ o₁) e = vtx (gridV o₀ o₁) e' := by
  have key : ∀ t x y t' x' y' : ZMod L,
      t + k + x - y = t' + k + x' - y' ↔ t + x - y = t' + x' - y' := by
    intro t x y t' x' y'
    rw [show t + k + x - y = (t + x - y) + k by abel,
      show t' + k + x' - y' = (t' + x' - y') + k by abel, add_left_inj]
  obtain ⟨a, bc, t⟩ := e
  obtain ⟨a', bc', t'⟩ := e'
  show (a, (bc.2, t + k + o₀ (a, bc) - o₁ (a, bc)))
      = (a', (bc'.2, t' + k + o₀ (a', bc') - o₁ (a', bc'))) ↔
    (a, (bc.2, t + o₀ (a, bc) - o₁ (a, bc))) = (a', (bc'.2, t' + o₀ (a', bc') - o₁ (a', bc')))
  simp only [Prod.mk.injEq, key]

end LiftedGridShift

/-! ## 17. Uniqueness of the path of a circuit (C1-R15, "each cycle is produced once") -/

section PathUnique

variable {Vtx P : Type*} {e₁ e₂ : P → Vtx}

/-- A step `(q, w)` of a walk leaves from a vertex `a` of the walk, and `q` joins `a` and
`w`. -/
theorem IsWalk.step_departure {x y : Vtx} {l : List (P × Vtx)} (hw : IsWalk e₁ e₂ x l y) :
    ∀ {q : P} {w : Vtx}, (q, w) ∈ l →
      ∃ a, Joins e₁ e₂ q a w ∧ a ∈ x :: l.map Prod.snd ∧ w ∈ l.map Prod.snd := by
  induction hw with
  | nil x => intro q w h; simp at h
  | @cons x y' y p l hj hw' ih =>
    intro q w h
    rcases List.mem_cons.1 h with h | h
    · have h1 : q = p := congrArg Prod.fst h
      have h2 : w = y' := congrArg Prod.snd h
      subst h1 h2
      exact ⟨x, hj, by simp, by simp⟩
    · obtain ⟨a, ha1, ha2, ha3⟩ := ih h
      refine ⟨a, ha1, ?_, ?_⟩
      · rw [List.map_cons]; exact List.mem_cons_of_mem _ ha2
      · rw [List.map_cons]; exact List.mem_cons_of_mem _ ha3

variable [DecidableEq Vtx] [DecidableEq P]

/-- In a circuit minus one of its edges, a trail is determined by its start and its edge
set. -/
theorem IsCircuit.trail_unique {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P} (hp : p ∈ C) :
    ∀ (l m : List (P × Vtx)) (x y : Vtx), IsWalk e₁ e₂ x l y → IsWalk e₁ e₂ x m y →
      (l.map Prod.fst).Nodup → (m.map Prod.fst).Nodup →
      (∀ s ∈ l, s.1 ∈ C.erase p) → (∀ s ∈ m, s.1 ∈ C.erase p) →
      (l.map Prod.fst).toFinset = (m.map Prod.fst).toFinset → l = m := by
  intro l
  induction l with
  | nil =>
    intro m x y _ _ _ _ _ _ hE
    cases m with
    | nil => rfl
    | cons t m₁ =>
      exfalso
      have h1 : t.1 ∈ ((t :: m₁).map Prod.fst).toFinset := by simp
      rw [← hE] at h1
      simp at h1
  | cons s l₁ ih =>
    intro m x y hw hwm hnd hndm hsub hsubm hE
    obtain ⟨q, z⟩ := s
    cases m with
    | nil =>
      exfalso
      have h1 : q ∈ (((q, z) :: l₁).map Prod.fst).toFinset := by simp
      rw [hE] at h1
      simp at h1
    | cons t m₁ =>
      obtain ⟨r, zr⟩ := t
      have hvn := hC.trail_nodup hp hw hnd hsub
      have hxl : x ∉ z :: l₁.map Prod.snd := (List.nodup_cons.1 hvn).1
      have hndc : q ∉ l₁.map Prod.fst ∧ (l₁.map Prod.fst).Nodup := List.nodup_cons.1 hnd
      have hndcm : r ∉ m₁.map Prod.fst ∧ (m₁.map Prod.fst).Nodup := List.nodup_cons.1 hndm
      cases hw with
      | cons hj hw₁ =>
        cases hwm with
        | cons hjm hwm₁ =>
          have hxr : x = e₁ r ∨ x = e₂ r := by
            rcases hjm with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1.symm
            · exact Or.inr h1.symm
          have hqq : r = q := by
            by_contra hne
            have hrmem : r ∈ (((q, z) :: l₁).map Prod.fst).toFinset := by
              rw [hE]; simp
            rw [List.mem_toFinset, List.map_cons, List.mem_cons] at hrmem
            rcases hrmem with h | h
            · exact hne h
            · obtain ⟨⟨r₂, w⟩, hs, hr₂⟩ := List.mem_map.1 h
              have hr₃ : r₂ = r := hr₂
              subst hr₃
              obtain ⟨a, ha1, ha2, ha3⟩ := hw₁.step_departure hs
              have hxaw : x = a ∨ x = w := by
                rcases ha1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hxr with h | h
                  · exact Or.inl (h.trans h1)
                  · exact Or.inr (h.trans h2)
                · rcases hxr with h | h
                  · exact Or.inr (h.trans h2)
                  · exact Or.inl (h.trans h1)
              apply hxl
              rcases hxaw with h | h
              · rw [h]; exact ha2
              · rw [h]; exact List.mem_cons_of_mem _ ha3
          subst hqq
          have hzz : zr = z := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hjm with ⟨g1, g2⟩ | ⟨g1, g2⟩
            · exact g2.symm.trans h2
            · exfalso
              apply hxl
              have h3 : x = z := g1.symm.trans h2
              rw [h3]
              exact List.mem_cons_self
            · exfalso
              apply hxl
              have h3 : x = z := g1.symm.trans h2
              rw [h3]
              exact List.mem_cons_self
            · exact g2.symm.trans h2
          subst hzz
          have hE₁ : (l₁.map Prod.fst).toFinset = (m₁.map Prod.fst).toFinset := by
            have h1 : r ∉ (l₁.map Prod.fst).toFinset := by
              rw [List.mem_toFinset]; exact hndc.1
            have h2 : r ∉ (m₁.map Prod.fst).toFinset := by
              rw [List.mem_toFinset]; exact hndcm.1
            simp only [List.map_cons, List.toFinset_cons] at hE
            rw [← Finset.erase_insert h1, hE, Finset.erase_insert h2]
          have h := ih m₁ zr y hw₁ hwm₁ hndc.2 hndcm.2
            (fun s hs => hsub s (List.mem_cons_of_mem _ hs))
            (fun s hs => hsubm s (List.mem_cons_of_mem _ hs)) hE₁
          rw [h]

/-- **C1-R15, uniqueness.**  The simple path of `IsCircuit.exists_path` is unique: a circuit
through `p` corresponds to exactly one path from `e₁ p` to `e₂ p`, so `Path::rec` produces
each cycle through the fixed edge once.  (Used only for the counts, not for soundness.) -/
theorem IsCircuit.path_unique {C : Finset P} (hC : IsCircuit e₁ e₂ C) {p : P} (hp : p ∈ C)
    {l m : List (P × Vtx)} (hl : IsWalk e₁ e₂ (e₁ p) l (e₂ p))
    (hm : IsWalk e₁ e₂ (e₁ p) m (e₂ p)) (hnd : (l.map Prod.fst).Nodup)
    (hndm : (m.map Prod.fst).Nodup) (hE : (l.map Prod.fst).toFinset = C.erase p)
    (hEm : (m.map Prod.fst).toFinset = C.erase p) : l = m := by
  have hsub : ∀ s ∈ l, s.1 ∈ C.erase p := fun s hs => by
    rw [← hE]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩)
  have hsubm : ∀ s ∈ m, s.1 ∈ C.erase p := fun s hs => by
    rw [← hEm]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨s, hs, rfl⟩)
  exact hC.trail_unique hp l m _ _ hl hm hnd hndm hsub hsubm (hE.trans hEm.symm)

end PathUnique

/-! ## 18. Completeness of the two-slice search skeleton (section 3, case A)

`VisitsA` is an abstract model of the recursion `DoubleLayer::rec` (`fast.cpp:112–141`): a
state is (selected positions `T`, forbidden positions `F`, `rem`).  A state that is not cut
by the count bound (`:116`) and is not closed (`:118`) branches on an option list
`strat T F rem`; the child for the option `o` selects `o` and forbids the options listed
before it.  That the C++ recursion visits these states is read off the code, not proved. -/

section CompletenessA

variable {P X ι : Type*} [DecidableEq P] [DecidableEq X]

/-- The states visited by the abstract two-slice search started at `(T₀, F₀, rem₀)`. -/
inductive VisitsA (cs : ι → P → X) (strat : Finset P → Finset P → ℕ → List P)
    (T₀ F₀ : Finset P) (rem₀ : ℕ) : Finset P → Finset P → ℕ → Prop
  | start : VisitsA cs strat T₀ F₀ rem₀ T₀ F₀ rem₀
  | child {T F : Finset P} {rem : ℕ} {before after : List P} {o : P} :
      VisitsA cs strat T₀ F₀ rem₀ T F rem →
      (∀ k, (oddFib (cs k) T).card ≤ rem) →
      (∃ k, (oddFib (cs k) T).Nonempty) →
      strat T F rem = before ++ o :: after →
      VisitsA cs strat T₀ F₀ rem₀ (insert o T) (F ∪ before.toFinset) (rem - 1)

/-- **Completeness of the two-slice skeleton (C1-R10 – R13 assembled, with C1-R6).**
Assume the option list of every surviving, non-closed state is the list of status-0 options
of *some* odd vertex after the tight filter (`hstrat`; the program takes the odd vertex with
fewest options).  Let `Γ` be a position set that is even in every class, contains no proper
nonempty closed subset (C1-R6 for a minimum logical), and satisfies I_A at the start state
(C1-R10).  Then the search visits a state with `T = Γ`; there every class has no odd vertex,
which is where `candidate` is called (`fast.cpp:118–120`). -/
theorem completeness_two_slices [Fintype P] (cs : ι → P → X)
    (strat : Finset P → Finset P → ℕ → List P) (T₀ F₀ : Finset P) (rem₀ : ℕ)
    (hstrat : ∀ T F rem, (∀ k, (oddFib (cs k) T).card ≤ rem) →
      (∃ k, (oddFib (cs k) T).Nonempty) →
      ∃ k x, x ∈ oddFib (cs k) T ∧ (∀ p ∈ strat T F rem, p ∉ T) ∧
        ∀ p, p ∉ T → p ∉ F → cs k p = x →
          (∀ k', rem ≤ (oddFib (cs k') T).card → cs k' p ∈ oddFib (cs k') T) →
          p ∈ strat T F rem)
    {Γ : Finset P} (hΓ : ∀ k, FibEven (cs k) Γ)
    (hminimal : ∀ T, T ⊆ Γ → T.Nonempty → (∀ k, FibEven (cs k) T) → T = Γ)
    (hT₀ : T₀ ⊆ Γ) (hT₀ne : T₀.Nonempty) (hF₀ : Disjoint F₀ Γ)
    (hrem₀ : Γ.card ≤ T₀.card + rem₀) :
    ∃ F rem, VisitsA cs strat T₀ F₀ rem₀ Γ F rem ∧ ∀ k, oddFib (cs k) Γ = ∅ := by
  have key : ∀ n : ℕ, ∀ T F rem, VisitsA cs strat T₀ F₀ rem₀ T F rem → T ⊆ Γ →
      T.Nonempty → Disjoint F Γ → Γ.card ≤ T.card + rem → (Γ \ T).card = n →
      ∃ F' rem', VisitsA cs strat T₀ F₀ rem₀ Γ F' rem' := by
    intro n
    induction n with
    | zero =>
      intro T F rem hvis hT _ _ _ hn
      have h1 : Γ ⊆ T := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
      have h2 : T = Γ := Finset.Subset.antisymm hT h1
      rw [h2] at hvis
      exact ⟨F, rem, hvis⟩
    | succ n ih =>
      intro T F rem hvis hT hTne hF hrem hn
      have hTΓ : T ≠ Γ := by
        intro h
        rw [h, Finset.sdiff_self] at hn
        simp at hn
      have hopen : ∃ k, (oddFib (cs k) T).Nonempty := by
        by_contra hcon
        apply hTΓ
        apply hminimal T hT hTne
        intro k y
        by_contra hodd
        exact hcon ⟨k, y, mem_oddFib.2 (Nat.not_even_iff_odd.1 hodd)⟩
      have hprune : ∀ k, (oddFib (cs k) T).card ≤ rem :=
        fun k => class_count_le (cs k) (hΓ k) hT hrem
      obtain ⟨k, x, hx, hoptsT, hopts⟩ := hstrat T F rem hprune hopen
      obtain ⟨before, o, after, hsplit, hoT, hsub, hdisj⟩ :=
        exists_child cs hΓ hT hF hrem k hx (strat T F rem) hoptsT hopts
      have hvis' := VisitsA.child hvis hprune hopen hsplit
      have hpos : 0 < rem := by
        have h1 := hprune k
        have h2 := Finset.card_pos.2 ⟨x, hx⟩
        omega
      have hcard : (insert o T).card = T.card + 1 := Finset.card_insert_of_notMem hoT
      have hoΓ : o ∈ Γ := hsub (Finset.mem_insert_self o T)
      have hn' : (Γ \ insert o T).card = n := by
        have h1 : Γ \ insert o T = (Γ \ T).erase o := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hoΓ, hoT⟩), hn]
        omega
      exact ih (insert o T) (F ∪ before.toFinset) (rem - 1) hvis' hsub
        ⟨o, Finset.mem_insert_self o T⟩ hdisj (by rw [hcard]; omega) hn'
  obtain ⟨F, rem, hvis⟩ := key _ T₀ F₀ rem₀ VisitsA.start hT₀ hT₀ne hF₀ hrem₀ rfl
  refine ⟨F, rem, hvis, fun k => ?_⟩
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  exact (Nat.not_even_iff_odd.2 (mem_oddFib.1 hy)) (hΓ k y)

end CompletenessA

/-! ## 19. The chain of cycles (C1-R16 iterated: "D is finite, so S is reached") -/

section CycleChain

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- **C1-R16 iterated (`cycle_chain_exists`).**  `D` is a decomposition of `S = D.biUnion id`
into pairwise disjoint parts, `S` satisfies the position checks, every nonempty proper
sub-union has an odd position (`hproper`; for a minimum logical and a decomposition into
circuits this is `oddPos_nonempty_of_proper`), and `pick` designates one odd position of a
partial support (`ul[0]` at `fast.cpp:277`).  Then the parts of `D` can be listed as a chain
that starts with `C₀` and in which every later part contains an edge at the position
designated for the union of the parts before it.  This is the path that `Cycles::sub` has to
follow; that no prune cuts it is the content of C1-R17 – R24. -/
theorem cycle_chain_exists {D : Finset (Finset (A × P))}
    (hdisj : (D : Set (Finset (A × P))).PairwiseDisjoint id) (hS : PosEven (D.biUnion id))
    (hproper : ∀ D', D' ⊆ D → D'.Nonempty → D' ≠ D → (oddPos (D'.biUnion id)).Nonempty)
    (pick : Finset (A × P) → P) (hpick : ∀ T, (oddPos T).Nonempty → pick T ∈ oddPos T)
    {C₀ : Finset (A × P)} (hC₀ : C₀ ∈ D) :
    ∃ chain : List (Finset (A × P)), chain.Nodup ∧ chain.toFinset = D ∧
      (∃ tail, chain = C₀ :: tail) ∧
      ∀ (pre : List (Finset (A × P))) (C : Finset (A × P)) (post : List (Finset (A × P))),
        chain = pre ++ C :: post → pre ≠ [] →
        ∃ a, (a, pick (pre.toFinset.biUnion id)) ∈ C := by
  have key : ∀ n : ℕ, ∀ r : List (Finset (A × P)), r.Nodup → r.toFinset ⊆ D →
      (∃ init, r = init ++ [C₀]) → (D \ r.toFinset).card = n →
      (∀ post C pre, r = post ++ C :: pre → pre ≠ [] →
        ∃ a, (a, pick (pre.toFinset.biUnion id)) ∈ C) →
      ∃ r' : List (Finset (A × P)), r'.Nodup ∧ r'.toFinset = D ∧
        (∃ init, r' = init ++ [C₀]) ∧
        ∀ post C pre, r' = post ++ C :: pre → pre ≠ [] →
          ∃ a, (a, pick (pre.toFinset.biUnion id)) ∈ C := by
    intro n
    induction n with
    | zero =>
      intro r hnd hsub hinit hn hQ
      have h1 : D ⊆ r.toFinset := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
      exact ⟨r, hnd, Finset.Subset.antisymm hsub h1, hinit, hQ⟩
    | succ n ih =>
      intro r hnd hsub hinit hn hQ
      have hneD : r.toFinset ≠ D := by
        intro h
        rw [h, Finset.sdiff_self] at hn
        simp at hn
      have hne : r.toFinset.Nonempty := by
        obtain ⟨init, rfl⟩ := hinit
        exact ⟨C₀, by simp⟩
      have hodd := hproper r.toFinset hsub hne hneD
      obtain ⟨a, C, hC, hCr, haC, -, -, -, -⟩ :=
        exists_next_cycle hdisj hsub hS (hpick _ hodd)
      have hCr' : C ∉ r := fun h => hCr (List.mem_toFinset.2 h)
      refine ih (C :: r) (List.nodup_cons.2 ⟨hCr', hnd⟩) ?_ ?_ ?_ ?_
      · rw [List.toFinset_cons]
        exact Finset.insert_subset hC hsub
      · obtain ⟨init, rfl⟩ := hinit
        exact ⟨C :: init, rfl⟩
      · have h1 : D \ (C :: r).toFinset = (D \ r.toFinset).erase C := by
          rw [List.toFinset_cons]
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hC, hCr⟩), hn]
        omega
      · intro post X pre hsplit hpre
        rcases List.cons_eq_append_iff.1 hsplit with ⟨_, h2⟩ | ⟨post', _, h2⟩
        · injection h2 with hX hpre'
          subst hX hpre'
          exact ⟨a, haC⟩
        · exact hQ post' X pre h2 hpre
  obtain ⟨r', hnd, hfin, ⟨init, hinit⟩, hQ⟩ := key _ [C₀] (by simp) (by simpa using hC₀)
    ⟨[], rfl⟩ rfl (by
      intro post C pre hsplit hpre
      rcases List.cons_eq_append_iff.1 hsplit with ⟨_, h2⟩ | ⟨post', _, h2⟩
      · injection h2 with _ h3
        exact absurd h3 hpre
      · simp at h2)
  refine ⟨r'.reverse, List.nodup_reverse.2 hnd, by rw [List.toFinset_reverse]; exact hfin,
    ⟨init.reverse, by rw [hinit]; simp⟩, ?_⟩
  intro pre C post hsplit hpre
  have h1 : r' = post.reverse ++ C :: pre.reverse := by
    have h2 := congrArg List.reverse hsplit
    rw [List.reverse_reverse] at h2
    rw [h2]
    simp
  obtain ⟨a, ha⟩ := hQ _ C _ h1 (by simpa using hpre)
  rw [List.toFinset_reverse] at ha
  exact ⟨a, ha⟩

end CycleChain

end QEDVerify.Code01

/-! ## Axiom audit -/

#print axioms QEDVerify.Code01.exists_two_slices
#print axioms QEDVerify.Code01.card_eq_two_mul_of_two_slices
#print axioms QEDVerify.Code01.four_le_card_slice
#print axioms QEDVerify.Code01.two_mul_card_slice_le
#print axioms QEDVerify.Code01.card_oddPos_le_rem
#print axioms QEDVerify.Code01.class_count_le
#print axioms QEDVerify.Code01.tight_class
#print axioms QEDVerify.Code01.unit_potential_bound
#print axioms QEDVerify.Code01.unit_potential_tight
#print axioms QEDVerify.Code01.exists_child
#print axioms QEDVerify.Code01.completeness_two_slices
#print axioms QEDVerify.Code01.root_invariant
#print axioms QEDVerify.Code01.card_oddPos_add_card_isolated_le
#print axioms QEDVerify.Code01.one_slice_residual'
#print axioms QEDVerify.Code01.fresh_budget_rem
#print axioms QEDVerify.Code01.cyclic_anchor
#print axioms QEDVerify.Code01.exists_anchored_minLogical
#print axioms QEDVerify.Code01.shiftPerm_isAut_mul
#print axioms QEDVerify.Code01.exists_shift_anchored
#print axioms QEDVerify.Code01.exists_shift_anchored_decomposition
#print axioms QEDVerify.Code01.exists_representative
#print axioms QEDVerify.Code01.shiftPerm_isAut_ofChecks
#print axioms QEDVerify.Code01.min_part_le_third
#print axioms QEDVerify.Code01.shortest_le_third
#print axioms QEDVerify.Code01.shortest_le_card_residual
#print axioms QEDVerify.Code01.card_part_le_of_not_one_slice
#print axioms QEDVerify.Code01.exists_next_cycle
#print axioms QEDVerify.Code01.cycle_chain_exists
#print axioms QEDVerify.Code01.oddPos_nonempty_of_proper
#print axioms QEDVerify.Code01.hops_le_walk_length
#print axioms QEDVerify.Code01.cost_le_fresh_count
#print axioms QEDVerify.Code01.veblen
#print axioms QEDVerify.Code01.IsCircuit.exists_path_length
#print axioms QEDVerify.Code01.IsCircuit.path_unique
#print axioms QEDVerify.Code01.exists_cycle_decomposition
#print axioms QEDVerify.Code01.mem_kerOf_gridChecks
#print axioms QEDVerify.Code01.mem_kerOf_liftedRows_iff
#print axioms QEDVerify.Code01.grid_simple
#print axioms QEDVerify.Code01.card_gridU_fibre
#print axioms QEDVerify.Code01.card_gridV_fibre
#print axioms QEDVerify.Code01.excluded_succ_of_even
#print axioms QEDVerify.Code01.card_inter_stabilizer_le_four
#print axioms QEDVerify.Code01.candidate_correct
#print axioms QEDVerify.Code01.fibreShift_isAut
#print axioms QEDVerify.Code01.vtx_gridU_shift
#print axioms QEDVerify.Code01.vtx_gridV_shift
