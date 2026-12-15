/-
code7 — rule C7-R3 of `verification/rules/BY_CODE.md`: `makeSeeds` / `polygons` / `canonical`
(`verification/rules/programs/code7/repeat.cpp` 90–141, cited as `P:n`) list every polygon
of length ≤ gmax up to translation. The proof uses the definitions of `IsPolygon`,
`Reach` and `Emitted` from `QEDVerify.Code07`.

Proved here
* `isPolygon_map` — a permutation that maps the row set onto itself maps polygons to
  polygons (the step that was missing).
* `seeds_complete` — the statement that was open, proved exactly as it was stated.  It is
  conditional: it starts from a listing `q 0, …, q (k-1)` and a translation `σ` such that
  `σ (q 0)` is a start vertex and the translated vertices pass the vertex filter (`hroot`,
  `hadm`), for an arbitrary filter `adm`.  By itself it is therefore not yet the catalogue's
  statement "for every polygon `X` there are `a` and `i` with `seeds[i] = τ^a(X)`".
* `isPolygon_rot`, `image_rot`, `polygon_walk` — a polygon may be read from any of its
  qubits; the rest of a polygon is a walk back to its first qubit.
* `seeds_complete_fibre` — the two conditions are discharged for the filter of the program
  (fibre not below the root's, P:105; `size + 1 + max(0, dist − 1) ≤ gmax`, P:107): read the
  polygon from a qubit of its lowest fibre and translate that qubit to a start vertex.
* `seeds_complete_shift` — the same for the translations `τ^a` with start vertices `t = 0`:
  the catalogue's statement of C7-R3, for the model `Emitted` of the recursion.

What remains a statement about code (hypotheses or modelling, not proved in Lean)
* `polygons` (P:102–125) behaves as the inductive predicate `Reach` / `Emitted` of
  `Code07.lean` §8 with the filter above, and `makeSeeds` (P:134) starts it at every qubit
  with `t = 0`;
* `canonical` (P:90–100) returns a translate of its argument (`hcanon`), and every recorded
  set is stored in that form in `seeds` (the de-duplication through `known`, P:117);
* the table `dist` of the search started at `root` (breadth-first search, P:135–136) is at
  most the length of every walk to `root` in the collinearity graph (`hdist`);
* the coordinates: fibre `q / m` and time `q % m` of a qubit, the translation adds 1 to the
  time and keeps the fibre (`hfib`, `htime`); the translation maps the row set onto itself
  (`hrows`, `hrows'`: S5, checked by prep); different rows are different sets (`hinj`:
  follows from S1 and S3, checked by prep).
-/
import QEDVerify.Code07

set_option linter.unusedSectionVars false

namespace QEDVerify.Code07.Open

open Finset

variable {ι Q : Type*} [DecidableEq Q]

/-- **Transport of a polygon.**  A permutation `σ` of the qubits that maps the row set onto
itself (every image of a row is a row, `hrows`; every row is the image of a row, `hrows'`)
maps a polygon to a polygon, provided different rows are different sets (`hinj`).  The rows
of the image polygon are the images of the rows. -/
theorem isPolygon_map {rows : ι → Finset Q} (hinj : Function.Injective rows)
    {σ : Equiv.Perm Q} (hrows : ∀ r, ∃ r', rows r' = (rows r).map σ.toEmbedding)
    (hrows' : ∀ r, ∃ r', rows r = (rows r').map σ.toEmbedding)
    {k : ℕ} {q : ℕ → Q} {c : ℕ → ι} (h : IsPolygon rows k q c) :
    ∃ c', IsPolygon rows k (fun i => σ (q i)) c' ∧
      ∀ i, rows (c' i) = (rows (c i)).map σ.toEmbedding := by
  choose f hf using hrows
  have hmem : ∀ r x, σ x ∈ rows (f r) ↔ x ∈ rows r := by
    intro r x
    rw [hf r, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine ⟨fun i => f (c i), ⟨h.three, ?_, ?_, ?_, ?_, ?_⟩, fun i => hf (c i)⟩
  · intro i hi j hj hq
    exact h.inj i hi j hj (σ.injective hq)
  · intro i hi j hj hc
    apply h.rows_inj i hi j hj
    apply hinj
    apply Finset.map_injective σ.toEmbedding
    rw [← hf, ← hf]
    exact congrArg rows hc
  · intro i hi
    exact (hmem _ _).2 (h.mem_left i hi)
  · intro i hi
    exact (hmem _ _).2 (h.mem_right i hi)
  · intro r i hi j hj hij hqi hqj
    obtain ⟨r0, hr0⟩ := hrows' r
    have hmem0 : ∀ x, σ x ∈ rows r ↔ x ∈ rows r0 := by
      intro x
      rw [hr0, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    have e : ∀ r1, r0 = r1 → r = f r1 := by
      rintro r1 rfl
      apply hinj
      rw [hr0, hf]
    rcases h.only r0 i hi j hj hij ((hmem0 _).1 hqi) ((hmem0 _).1 hqj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e _ h1, h2⟩
    · exact Or.inr ⟨e _ h1, h2⟩

/-- **C7-R3 up to translation, for one listing and an abstract filter and `canonical`.**

* `G` — the translations `τ^a`, closed under composition; each maps the row set onto
  itself (`hrows`, `hrows'`: S5);
* `hinj` — different rows are different sets (follows from S1 and S3);
* `Roots` — the start vertices of `makeSeeds` (the qubits with `t = 0`, P:134);
* `adm root` — the vertex filter of the search started at `root` (P:105, P:107);
* `canon` — `canonical` (P:90–100), of which only "returns a translate of its argument" is
  assumed; the seeds are the sets `canon S` for `S` recorded by some search.

Statement: let a polygon be listed from a vertex `q 0` that some translation `σ` moves to a
start vertex, in such a way that the translated vertices pass the filter.  Then a translate
of its vertex set is a seed.

Proof: the translated listing `σ (q i)` is a polygon (`isPolygon_map`), so the search
started at `σ (q 0)` records its vertex set (`Code07.polygon_emitted`); `canon` moves that
set by some `σ₂ ∈ G`, and `σ₂ * σ ∈ G` (`hmul`).  The hypotheses `hroot` and `hadm` are
discharged in `seeds_complete_fibre`. -/
theorem seeds_complete {rows : ι → Finset Q} (hinj : Function.Injective rows) {gmax : ℕ}
    (G : Set (Equiv.Perm Q)) (hmul : ∀ σ ∈ G, ∀ σ' ∈ G, σ' * σ ∈ G)
    (hrows : ∀ σ ∈ G, ∀ r, ∃ r', rows r' = (rows r).map σ.toEmbedding)
    (hrows' : ∀ σ ∈ G, ∀ r, ∃ r', rows r = (rows r').map σ.toEmbedding)
    (Roots : Set Q) (adm : Q → ℕ → Q → Prop) (canon : Finset Q → Finset Q)
    (hcanon : ∀ S, ∃ σ ∈ G, canon S = S.map σ.toEmbedding)
    {k : ℕ} {q : ℕ → Q} {c : ℕ → ι} (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax)
    {σ : Equiv.Perm Q} (hσ : σ ∈ G) (hroot : σ (q 0) ∈ Roots)
    (hadm : ∀ i, 1 ≤ i → i < k → adm (σ (q 0)) i (σ (q i))) :
    ∃ σ' ∈ G, ∃ root ∈ Roots, ∃ S, Emitted rows (adm root) gmax root S ∧
      canon S = ((Finset.range k).image q).map σ'.toEmbedding := by
  obtain ⟨c', hpoly', -⟩ := isPolygon_map hinj (hrows σ hσ) (hrows' σ hσ) hpoly
  have hem := polygon_emitted (adm := adm (σ (q 0))) hpoly' hk hadm
  obtain ⟨σ₂, hσ₂, hc⟩ := hcanon ((Finset.range k).image fun i => σ (q i))
  refine ⟨σ₂ * σ, hmul σ hσ σ₂ hσ₂, σ (q 0), hroot, _, hem, ?_⟩
  rw [hc]
  ext y
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_range, Equiv.toEmbedding_apply,
    Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨q i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨σ (q i), ⟨i, hi, rfl⟩, rfl⟩

/-! ### From one listing to every polygon: rotation, lowest fibre, distance filter -/

/-- A polygon read from its `i`-th qubit is a polygon (same rows, same rotation). -/
theorem isPolygon_rot {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) (i : ℕ) :
    IsPolygon rows k (fun j => q ((i + j) % k)) (fun j => c ((i + j) % k)) := by
  have hk := h.three
  have hk0 : 0 < k := by omega
  have hlt : ∀ j, (i + j) % k < k := fun j => Nat.mod_lt _ hk0
  have hinj : ∀ a, a < k → ∀ b, b < k → (i + a) % k = (i + b) % k → a = b := by
    intro a ha b hb hab
    have h1 : Nat.ModEq k a b := Nat.ModEq.add_left_cancel' i hab
    have h2 : a % k = b % k := h1
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have hstep : ∀ j, (i + (j + 1) % k) % k = ((i + j) % k + 1) % k := by
    intro j
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hq
    exact hinj a ha b hb (h.inj _ (hlt a) _ (hlt b) hq)
  · intro a ha b hb hc
    exact hinj a ha b hb (h.rows_inj _ (hlt a) _ (hlt b) hc)
  · intro j _
    exact h.mem_left _ (hlt j)
  · intro j _
    show q ((i + (j + 1) % k) % k) ∈ rows (c ((i + j) % k))
    rw [hstep]
    exact h.mem_right _ (hlt j)
  · intro r a ha b hb hab hqa hqb
    have hne : (i + a) % k ≠ (i + b) % k := fun e => hab (hinj a ha b hb e)
    rcases h.only r _ (hlt a) _ (hlt b) hne hqa hqb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨h1, hinj b hb _ (Nat.mod_lt _ hk0) ?_⟩
      rw [hstep]
      exact h2
    · right
      refine ⟨h1, hinj a ha _ (Nat.mod_lt _ hk0) ?_⟩
      rw [hstep]
      exact h2

/-- Reading a polygon from another qubit does not change its vertex set. -/
theorem image_rot {k : ℕ} (hk : 0 < k) (q : ℕ → Q) (i : ℕ) :
    (Finset.range k).image (fun j => q ((i + j) % k)) = (Finset.range k).image q := by
  ext y
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact ⟨(i + j) % k, Nat.mod_lt _ hk, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + k - i % k) % k, Nat.mod_lt _ hk, ?_⟩
    have hlt := Nat.mod_lt i hk
    have hdm := Nat.div_add_mod i k
    have e : i + (j + k - i % k) = j + k * (i / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.add_mod_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The rest of a polygon is a walk back to its first qubit in the collinearity graph:
`k − i` edges from `q i` to `q 0` (the argument of `Code07.polygon_dist_le`, with the walk
itself as the conclusion). -/
theorem polygon_walk {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < k) :
    ∃ w : (collin rows).Walk (q i) (q 0), w.length = k - i := by
  have hk := h.three
  have hadj : ∀ j, j + 1 < k → (collin rows).Adj (q j) (q (j + 1)) := by
    intro j hj
    refine ⟨fun heq => ?_, c j, h.mem_left j (by omega), ?_⟩
    · have := h.inj j (by omega) (j + 1) hj heq
      omega
    · have h1 := h.mem_right j (by omega)
      rwa [Nat.mod_eq_of_lt hj] at h1
  have hlast : (collin rows).Adj (q (k - 1)) (q 0) := by
    refine ⟨fun heq => ?_, c (k - 1), h.mem_left (k - 1) (by omega), ?_⟩
    · have := h.inj (k - 1) (by omega) 0 (by omega) heq
      omega
    · have h1 := h.mem_right (k - 1) (by omega)
      have e : k - 1 + 1 = k := by omega
      rwa [e, Nat.mod_self] at h1
  have hwalk : ∀ d, 1 ≤ d → d < k →
      ∃ w : (collin rows).Walk (q (k - d)) (q 0), w.length = d := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
      intro _ hd
      by_cases hd0 : d = 0
      · subst hd0
        exact ⟨SimpleGraph.Walk.cons hlast SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
        have h2 := hadj (k - (d + 1)) (by omega)
        have e : k - (d + 1) + 1 = k - d := by omega
        rw [e] at h2
        exact ⟨SimpleGraph.Walk.cons h2 w, by rw [SimpleGraph.Walk.length_cons, hw]⟩
  have e : k - (k - i) = i := by omega
  have := hwalk (k - i) (by omega) (by omega)
  rwa [e] at this

/-- **C7-R3 for the model of `polygons`, general symmetry set.**

In addition to the data of `seeds_complete`:
* `fib` — the fibre index of a qubit (`q / m`), invariant under `G` (`hfib`);
* `hanchor` — every qubit is moved to a start vertex by some element of `G`;
* `dist root x` — the entry for `x` of the distance table of the search started at `root`
  (P:135–136); assumed: it is at most the length of every walk from `x` to `root` in the
  collinearity graph (true of a breadth-first search; an unreachable `x` has no walk).

The filter of the search started at `root` is the one of the program: the fibre of `x` is
not below that of the root (P:105) and `size + 1 + max(0, dist[x] − 1) ≤ gmax` (P:107;
subtraction in `ℕ` is truncated, so `dist root x - 1` is `max(0, dist − 1)`).

Statement: for every polygon of length `k ≤ gmax`, a translate of its vertex set is
`canon S` for a set `S` recorded by the search started at some start vertex.

Proof: read the polygon from a qubit `q j` of its lowest fibre (`isPolygon_rot`; the vertex
set is the same, `image_rot`) and take `σ ∈ G` moving `q j` to a start vertex.  The fibre
condition holds because `σ` keeps fibres; the distance condition because the rest of the
translated polygon is a walk of `k − i` edges back to the root (`polygon_walk`).  Then
`seeds_complete`. -/
theorem seeds_complete_fibre {rows : ι → Finset Q} (hinj : Function.Injective rows) {gmax : ℕ}
    (G : Set (Equiv.Perm Q)) (hmul : ∀ σ ∈ G, ∀ σ' ∈ G, σ' * σ ∈ G)
    (hrows : ∀ σ ∈ G, ∀ r, ∃ r', rows r' = (rows r).map σ.toEmbedding)
    (hrows' : ∀ σ ∈ G, ∀ r, ∃ r', rows r = (rows r').map σ.toEmbedding)
    (fib : Q → ℕ) (hfib : ∀ σ ∈ G, ∀ x, fib (σ x) = fib x)
    (Roots : Set Q) (hanchor : ∀ x, ∃ σ ∈ G, σ x ∈ Roots)
    (dist : Q → Q → ℕ)
    (hdist : ∀ root x (w : (collin rows).Walk x root), dist root x ≤ w.length)
    (canon : Finset Q → Finset Q) (hcanon : ∀ S, ∃ σ ∈ G, canon S = S.map σ.toEmbedding)
    {k : ℕ} {q : ℕ → Q} {c : ℕ → ι} (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax) :
    ∃ σ' ∈ G, ∃ root ∈ Roots, ∃ S,
      Emitted rows (fun size x => fib root ≤ fib x ∧ size + 1 + (dist root x - 1) ≤ gmax)
        gmax root S ∧
      canon S = ((Finset.range k).image q).map σ'.toEmbedding := by
  have hk3 := hpoly.three
  have hk0 : 0 < k := by omega
  -- a qubit of the lowest fibre, and the polygon read from it
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.range k) (fun j => fib (q j))
    ⟨0, Finset.mem_range.2 hk0⟩
  rw [Finset.mem_range] at hj
  have hrot := isPolygon_rot hpoly j
  have h0 : (j + 0) % k = j := by rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
  -- the translation that moves this qubit to a start vertex
  obtain ⟨σ, hσ, hroot⟩ := hanchor (q j)
  have hroot' : σ (q ((j + 0) % k)) ∈ Roots := by rw [h0]; exact hroot
  obtain ⟨c', hpoly', -⟩ := isPolygon_map hinj (hrows σ hσ) (hrows' σ hσ) hrot
  -- the vertex filter along the translated listing
  have hadm : ∀ i, 1 ≤ i → i < k →
      fib (σ (q ((j + 0) % k))) ≤ fib (σ (q ((j + i) % k))) ∧
        i + 1 + (dist (σ (q ((j + 0) % k))) (σ (q ((j + i) % k))) - 1) ≤ gmax := by
    intro i hi1 hi
    constructor
    · rw [hfib σ hσ, hfib σ hσ, h0]
      exact hjmin _ (Finset.mem_range.2 (Nat.mod_lt _ hk0))
    · obtain ⟨w, hw⟩ := polygon_walk hpoly' hi1 hi
      have hd : dist (σ (q ((j + 0) % k))) (σ (q ((j + i) % k))) ≤ w.length := hdist _ _ w
      rw [hw] at hd
      omega
  obtain ⟨σ', hσ', root, hr, S, hS, hc⟩ := seeds_complete hinj G hmul hrows hrows' Roots
    (fun root size x => fib root ≤ fib x ∧ size + 1 + (dist root x - 1) ≤ gmax) canon hcanon
    hrot hk hσ hroot' hadm
  exact ⟨σ', hσ', root, hr, S, hS, by rw [hc, image_rot hk0]⟩

/-! ### The translations `τ^a` -/

private theorem map_mul (σ σ' : Equiv.Perm Q) (S : Finset Q) :
    S.map (σ' * σ).toEmbedding = (S.map σ.toEmbedding).map σ'.toEmbedding := by
  ext y
  rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_map_equiv]
  rfl

private theorem rows_pow {rows : ι → Finset Q} {τ : Equiv.Perm Q}
    (hrows : ∀ r, ∃ r', rows r' = (rows r).map τ.toEmbedding) (a : ℕ) :
    ∀ r, ∃ r', rows r' = (rows r).map (τ ^ a).toEmbedding := by
  induction a with
  | zero =>
    intro r
    refine ⟨r, ?_⟩
    ext y
    rw [pow_zero, Finset.mem_map_equiv]
    rfl
  | succ a ih =>
    intro r
    obtain ⟨r1, h1⟩ := hrows r
    obtain ⟨r2, h2⟩ := ih r1
    exact ⟨r2, by rw [h2, h1, pow_succ, map_mul]⟩

private theorem rows_pow' {rows : ι → Finset Q} {τ : Equiv.Perm Q}
    (hrows' : ∀ r, ∃ r', rows r = (rows r').map τ.toEmbedding) (a : ℕ) :
    ∀ r, ∃ r', rows r = (rows r').map (τ ^ a).toEmbedding := by
  induction a with
  | zero =>
    intro r
    refine ⟨r, ?_⟩
    ext y
    rw [pow_zero, Finset.mem_map_equiv]
    rfl
  | succ a ih =>
    intro r
    obtain ⟨r1, h1⟩ := hrows' r
    obtain ⟨r2, h2⟩ := ih r1
    exact ⟨r2, by rw [pow_succ', map_mul, ← h2, ← h1]⟩

private theorem apply_pow {α : Type*} {f : Q → α} {τ : Equiv.Perm Q}
    (hf : ∀ x, f (τ x) = f x) (a : ℕ) (x : Q) : f ((τ ^ a) x) = f x := by
  induction a generalizing x with
  | zero => rw [pow_zero]; rfl
  | succ a ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, hf]

private theorem time_pow' {m : ℕ} {time : Q → ZMod m} {τ : Equiv.Perm Q}
    (hτ : ∀ x, time (τ x) = time x + 1) (a : ℕ) (x : Q) :
    time ((τ ^ a) x) = time x + (a : ZMod m) := by
  induction a generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, hτ]
    push_cast
    ring

/-- **C7-R3 (the catalogue's statement, for the model of `polygons`).**  Let `τ` map the
row set onto itself (S5), keep the fibre and add 1 to the time `t ∈ ℤ/m` of a qubit, and
let `canonical` return a translate `τ^a` of its argument.  Then for every polygon `X` of
length `k ≤ gmax` there are `a` and a set `S`, recorded by the search started at a qubit
`root` with `t = 0` under the filter of the program, with `canonical(S) = τ^a(X)`; the
program stores `canonical(S)` in `seeds` (P:117).

Catalogue: "for every polygon X of length k ∈ [3, gmax] there are a ∈ ℤ/127 and an index i
with seeds[i] = τ^a(X) as a set"; `3 ≤ k` is part of `IsPolygon`. -/
theorem seeds_complete_shift {m : ℕ} [NeZero m] {rows : ι → Finset Q}
    (hinj : Function.Injective rows) {gmax : ℕ} (τ : Equiv.Perm Q)
    (hrows : ∀ r, ∃ r', rows r' = (rows r).map τ.toEmbedding)
    (hrows' : ∀ r, ∃ r', rows r = (rows r').map τ.toEmbedding)
    (fib : Q → ℕ) (hfib : ∀ x, fib (τ x) = fib x)
    (time : Q → ZMod m) (htime : ∀ x, time (τ x) = time x + 1)
    (dist : Q → Q → ℕ)
    (hdist : ∀ root x (w : (collin rows).Walk x root), dist root x ≤ w.length)
    (canon : Finset Q → Finset Q)
    (hcanon : ∀ S, ∃ a : ℕ, canon S = S.map (τ ^ a).toEmbedding)
    {k : ℕ} {q : ℕ → Q} {c : ℕ → ι} (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax) :
    ∃ (a : ℕ) (root : Q) (S : Finset Q), time root = 0 ∧
      Emitted rows (fun size x => fib root ≤ fib x ∧ size + 1 + (dist root x - 1) ≤ gmax)
        gmax root S ∧
      canon S = ((Finset.range k).image q).map (τ ^ a).toEmbedding := by
  obtain ⟨σ', ⟨a, rfl⟩, root, hroot, S, hS, hc⟩ :=
    seeds_complete_fibre hinj (Set.range fun a : ℕ => τ ^ a)
      (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        exact ⟨b + a, pow_add τ b a⟩)
      (by
        rintro _ ⟨a, rfl⟩
        exact rows_pow hrows a)
      (by
        rintro _ ⟨a, rfl⟩
        exact rows_pow' hrows' a)
      fib
      (by
        rintro _ ⟨a, rfl⟩ x
        exact apply_pow hfib a x)
      {x | time x = 0}
      (by
        intro x
        refine ⟨τ ^ (-(time x)).val, ⟨_, rfl⟩, ?_⟩
        show time ((τ ^ (-(time x)).val) x) = 0
        rw [time_pow' htime, ZMod.natCast_zmod_val, add_neg_cancel])
      dist hdist canon
      (by
        intro S
        obtain ⟨a, ha⟩ := hcanon S
        exact ⟨τ ^ a, ⟨a, rfl⟩, ha⟩)
      hpoly hk
  exact ⟨a, root, S, hroot, hS, hc⟩

end QEDVerify.Code07.Open

/-! ## Axiom audit — expected: only `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms QEDVerify.Code07.Open.isPolygon_map
#print axioms QEDVerify.Code07.Open.seeds_complete
#print axioms QEDVerify.Code07.Open.seeds_complete_fibre
#print axioms QEDVerify.Code07.Open.seeds_complete_shift
