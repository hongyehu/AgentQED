/-
Moore bound.

Several searches conclude "a support this small must contain a short cycle" from the Moore
bound: a finite simple graph in which every vertex has degree at least `d + 1` and every
cycle has length at least `g` has at least `M(d, g)` vertices, where

* `g = 2h + 1`:  `M = 1 + (d + 1) * (1 + d + ⋯ + d ^ (h - 1))`   (count around a vertex),
* `g = 2h`:      `M = 2 * (1 + d + ⋯ + d ^ (h - 1))`             (count around an edge).

Everything in this file is proved (no `sorry`, no axioms beyond Lean's three standard ones;
see the `#print axioms` block at the end).

Main statements (`G : SimpleGraph V`, `V` a nonempty finite type, `hdeg : ∀ v, d + 1 ≤ G.degree v`):

* `exists_isCycle_of_two_paths` — two distinct paths with the same endpoints give a cycle
  of length at most the sum of their lengths.
* `moore_odd`  — if every cycle has length `≥ 2h + 1` then
  `1 + (d + 1) * ∑ i ∈ range h, d ^ i ≤ |V|`.
* `moore_even` — if every cycle has length `≥ 2h` then `2 * ∑ i ∈ range h, d ^ i ≤ |V|`.
* `moore_odd_egirth`, `moore_even_egirth` — the same with the hypothesis written as
  `2h + 1 ≤ G.egirth`, resp. `2h ≤ G.egirth` (`egirth = ⊤` for an acyclic graph).
* `moore_cubic_odd`, `moore_cubic_even`, `moore_quartic_odd`, `moore_quartic_even` — closed
  forms for minimum degree 3 and 4.
* `exists_cycle_le_of_card_lt_odd`, `exists_cycle_lt_of_card_lt_even` and their cubic /
  quartic versions — the contrapositive used by the searches: too few vertices force a
  cycle of length `≤ 2h`, resp. `< 2h`.

Proof.  Fix a root `v` and a set `B` of neighbours of `v`.  `level G v B i` is the set of
ends of paths of length `i + 1` from `v` whose first step lands in `B`.  Without short
cycles, a path to `w` meets the neighbours of `w` only in its last-but-one vertex, so `w`
has `d` neighbours each extending the path, and two different `w` share no such neighbour;
hence the levels grow by a factor `d`, and they are pairwise disjoint.  The odd case takes
`B` = all neighbours of a vertex; the even case takes an edge `a b` and the two trees
rooted at `a` (first step `≠ b`) and at `b` (first step `≠ a`), which are disjoint.
-/
import Mathlib

namespace QEDVerify.Moore

open Finset

variable {V : Type*} {G : SimpleGraph V}

/-- **Two paths give a short cycle.**  If `p ≠ q` are two paths with the same endpoints,
the graph has a cycle of length at most `p.length + q.length`. -/
theorem exists_isCycle_of_two_paths {u v : V} {p q : G.Walk u v} (hp : p.IsPath)
    (hq : q.IsPath) (hne : p ≠ q) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ p.length + q.length := by
  classical
  -- the graph spanned by the edges of `p` and `q`
  set H : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges ∨ e ∈ q.edges} with hH
  have hHG : H ≤ G := by
    rw [hH, SimpleGraph.fromEdgeSet_le]
    rintro e ⟨he | he, -⟩
    · exact p.edges_subset_edgeSet he
    · exact q.edges_subset_edgeSet he
  have hpH : ∀ e, e ∈ p.edges → e ∈ H.edgeSet := by
    intro e he
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
  have hqH : ∀ e, e ∈ q.edges → e ∈ H.edgeSet := by
    intro e he
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)⟩
  -- it has two distinct paths between `u` and `v`, so it is not a forest
  have hacyc : ¬ H.IsAcyclic := by
    intro hac
    have h1 := (hac.subsingleton_path u v).elim ⟨p.transfer H hpH, hp.transfer hpH⟩
      ⟨q.transfer H hqH, hq.transfer hqH⟩
    have h2 : p.transfer H hpH = q.transfer H hqH := congrArg Subtype.val h1
    apply hne
    apply SimpleGraph.Walk.ext_support
    have h3 := congrArg SimpleGraph.Walk.support h2
    simpa using h3
  unfold SimpleGraph.IsAcyclic at hacyc
  push Not at hacyc
  obtain ⟨x, c, hc⟩ := hacyc
  -- a cycle there uses each edge once, and all its edges are edges of `p` or `q`
  refine ⟨x, c.mapLe hHG, hc.mapLe hHG, ?_⟩
  rw [SimpleGraph.Walk.length_mapLe]
  have hsub : c.edges ⊆ p.edges ++ q.edges := by
    intro e he
    have h4 := c.edges_subset_edgeSet he
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet] at h4
    exact List.mem_append.2 h4.1
  have h5 := (hc.isCircuit.isTrail.edges_nodup.subperm hsub).length_le
  simpa [SimpleGraph.Walk.length_edges] using h5

/-- A single edge is a path. -/
theorem isPath_edge {x w : V} (hadj : G.Adj x w) :
    (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil : G.Walk x w).IsPath := by
  rw [SimpleGraph.Walk.cons_isPath_iff]
  refine ⟨SimpleGraph.Walk.IsPath.nil, ?_⟩
  simpa using hadj.ne

/-- If every cycle has length `≥ g` and `p` is a path to `w` of length `< g - 1`, the only
vertex of `p` adjacent to `w` is the last-but-one vertex of `p`. -/
theorem eq_getVert_of_adj_end {g : ℕ}
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    {v w x : V} {p : G.Walk v w} (hp : p.IsPath) (hlen : p.length + 1 < g)
    (hx : x ∈ p.support) (hadj : G.Adj x w) : x = p.getVert (p.length - 1) := by
  classical
  have hq := hp.dropUntil hx
  have he := isPath_edge hadj
  by_cases hEq : p.dropUntil x hx = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
  · have hlen2 : (p.dropUntil x hx).length = 1 := by rw [hEq]; simp
    have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hx)
    rw [SimpleGraph.Walk.length_append, hlen2] at hspec
    have h1 : p.length - 1 = (p.takeUntil x hx).length := by omega
    rw [h1, SimpleGraph.Walk.getVert_length_takeUntil]
  · obtain ⟨y, c, hc, hcl⟩ := exists_isCycle_of_two_paths hq he hEq
    have h1 := hg y c hc
    have h2 := p.length_dropUntil_le_length hx
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hcl
    omega

section Levels

variable [Fintype V]

open Classical in
/-- `level G v B i` is the set of ends of paths of length `i + 1` that start at `v` and whose
first step lands in `B`. -/
noncomputable def level (G : SimpleGraph V) (v : V) (B : Finset V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun w =>
    ∃ p : G.Walk v w, p.IsPath ∧ p.length = i + 1 ∧ p.getVert 1 ∈ B

theorem mem_level {v : V} {B : Finset V} {i : ℕ} {w : V} :
    w ∈ level G v B i ↔
      ∃ p : G.Walk v w, p.IsPath ∧ p.length = i + 1 ∧ p.getVert 1 ∈ B := by
  simp [level]

/-- Level `0` contains `B` when `B` consists of neighbours of the root. -/
theorem subset_level_zero {v : V} {B : Finset V} (hB : ∀ x ∈ B, G.Adj v x) :
    B ⊆ level G v B 0 := by
  intro x hx
  rw [mem_level]
  exact ⟨SimpleGraph.Walk.cons (hB x hx) SimpleGraph.Walk.nil, isPath_edge _, by simp,
    by simpa using hx⟩

/-- The root is in no level. -/
theorem root_notMem_level (v : V) (B : Finset V) (i : ℕ) : v ∉ level G v B i := by
  intro h
  obtain ⟨p, hp, hpl, -⟩ := mem_level.1 h
  have h1 := SimpleGraph.Walk.length_eq_zero_iff.2 (SimpleGraph.Walk.isPath_iff_nil.1 hp)
  omega

/-- Different levels are disjoint when there is no cycle of length `≤ i + j + 2`. -/
theorem level_disjoint {g : ℕ} (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    (v : V) (B : Finset V) {i j : ℕ} (hij : i ≠ j) (h : i + j + 2 < g) :
    Disjoint (level G v B i) (level G v B j) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨p, hp, hpl, -⟩ := mem_level.1 hx
  obtain ⟨q, hq, hql, -⟩ := mem_level.1 hx'
  have hne : p ≠ q := by
    intro hpq
    rw [hpq] at hpl
    omega
  obtain ⟨y, c, hc, hcl⟩ := exists_isCycle_of_two_paths hp hq hne
  have h1 := hg y c hc
  omega

/-- **Growth.**  With all degrees `≥ d + 1` and no cycle of length `≤ 2 i + 4`, level `i + 1`
is at least `d` times as large as level `i`. -/
theorem level_succ_card [DecidableRel G.Adj] {d g : ℕ} (hdeg : ∀ w, d + 1 ≤ G.degree w)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    (v : V) (B : Finset V) (i : ℕ) (hi : 2 * i + 4 < g) :
    d * (level G v B i).card ≤ (level G v B (i + 1)).card := by
  classical
  -- `N w`: neighbours of `w` that extend some path to `w`
  let N : V → Finset V := fun w => (G.neighborFinset w).filter fun x =>
    ∃ p : G.Walk v w, p.IsPath ∧ p.length = i + 1 ∧ p.getVert 1 ∈ B ∧ x ∉ p.support
  have hNsub : ∀ w ∈ level G v B i, N w ⊆ level G v B (i + 1) := by
    intro w _ x hx
    obtain ⟨hxw, p, hp, hpl, hpB, hxp⟩ := Finset.mem_filter.1 hx
    have hadj : G.Adj w x := (G.mem_neighborFinset w x).1 hxw
    rw [mem_level]
    refine ⟨p.concat hadj, hp.concat hxp hadj, by simp [hpl], ?_⟩
    have h1 : 1 ≤ p.length := by omega
    rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
    simpa [h1] using hpB
  have hNcard : ∀ w ∈ level G v B i, d ≤ (N w).card := by
    intro w hw
    obtain ⟨p, hp, hpl, hpB⟩ := mem_level.1 hw
    have hsub : (G.neighborFinset w).erase (p.getVert (p.length - 1)) ⊆ N w := by
      intro x hx
      obtain ⟨hne, hxw⟩ := Finset.mem_erase.1 hx
      refine Finset.mem_filter.2 ⟨hxw, p, hp, hpl, hpB, fun hxp => hne ?_⟩
      have hadj : G.Adj w x := (G.mem_neighborFinset w x).1 hxw
      exact eq_getVert_of_adj_end hg hp (by omega) hxp hadj.symm
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset w)
      (a := p.getVert (p.length - 1))
    have h3 := hdeg w
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
    omega
  have hdisj : ((level G v B i : Finset V) : Set V).PairwiseDisjoint N := by
    intro w _ w' _ hww
    change Disjoint (N w) (N w')
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hxw, p, hp, hpl, hpB, hxp⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxw', p', hp', hpl', hpB', hxp'⟩ := Finset.mem_filter.1 hx'
    have hadj : G.Adj w x := (G.mem_neighborFinset w x).1 hxw
    have hadj' : G.Adj w' x := (G.mem_neighborFinset w' x).1 hxw'
    have hne : p.concat hadj ≠ p'.concat hadj' := by
      intro hcc
      have h1 := congrArg SimpleGraph.Walk.penultimate hcc
      simp only [SimpleGraph.Walk.penultimate_concat] at h1
      exact hww h1
    obtain ⟨y, c, hc, hcl⟩ :=
      exists_isCycle_of_two_paths (hp.concat hxp hadj) (hp'.concat hxp' hadj') hne
    have h1 := hg y c hc
    simp only [SimpleGraph.Walk.length_concat] at hcl
    omega
  calc d * (level G v B i).card = ∑ _w ∈ level G v B i, d := by simp [mul_comm]
    _ ≤ ∑ w ∈ level G v B i, (N w).card := Finset.sum_le_sum hNcard
    _ = ((level G v B i).biUnion N).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (level G v B (i + 1)).card := Finset.card_le_card (Finset.biUnion_subset.2 hNsub)

/-- Level `i` has at least `|B| * d ^ i` vertices when there is no cycle of length
`≤ 2 i + 2`. -/
theorem card_level_ge [DecidableRel G.Adj] {d g : ℕ} (hdeg : ∀ w, d + 1 ≤ G.degree w)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    (v : V) (B : Finset V) (hB : ∀ x ∈ B, G.Adj v x) (i : ℕ) (hi : 2 * i + 2 < g) :
    B.card * d ^ i ≤ (level G v B i).card := by
  induction i with
  | zero => simpa using Finset.card_le_card (subset_level_zero hB)
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := level_succ_card hdeg hg v B i (by omega)
    calc B.card * d ^ (i + 1) = d * (B.card * d ^ i) := by ring
      _ ≤ d * (level G v B i).card := Nat.mul_le_mul_left d h1
      _ ≤ (level G v B (i + 1)).card := h2

open Classical in
/-- The root together with levels `0, …, k - 1`: the vertices reached by the paths of length
`≤ k` from `v` whose first step lands in `B`. -/
noncomputable def tree (G : SimpleGraph V) (v : V) (B : Finset V) (k : ℕ) : Finset V :=
  insert v ((Finset.range k).biUnion (level G v B))

/-- **Size of a tree.**  With all degrees `≥ d + 1` and no cycle of length `≤ 2 k`, the tree
of depth `k` below `B` has at least `1 + |B| * (1 + d + ⋯ + d ^ (k - 1))` vertices. -/
theorem card_tree_ge [DecidableRel G.Adj] {d g : ℕ} (hdeg : ∀ w, d + 1 ≤ G.degree w)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    (v : V) (B : Finset V) (hB : ∀ x ∈ B, G.Adj v x) (k : ℕ) (hk : 2 * k < g) :
    1 + B.card * ∑ i ∈ range k, d ^ i ≤ (tree G v B k).card := by
  classical
  have hdisj : ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint (level G v B) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    exact level_disjoint hg v B hij (by omega)
  have hroot : v ∉ (range k).biUnion (level G v B) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact root_notMem_level v B i hi
  unfold tree
  rw [Finset.card_insert_of_notMem hroot, Finset.card_biUnion hdisj, add_comm, Finset.mul_sum]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun i hi => ?_) 1
  exact card_level_ge hdeg hg v B hB i (by have := Finset.mem_range.1 hi; omega)

/-- Every vertex of the tree is reached by a path of length `≤ k` that is either trivial or
starts with a step into `B`. -/
theorem exists_path_of_mem_tree {v : V} {B : Finset V} {k : ℕ} {x : V}
    (hx : x ∈ tree G v B k) :
    ∃ p : G.Walk v x, p.IsPath ∧ p.length ≤ k ∧ (p.length = 0 ∨ p.getVert 1 ∈ B) := by
  classical
  unfold tree at hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, Or.inl rfl⟩
  · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨p, hp, hpl, hpB⟩ := mem_level.1 hxi
    exact ⟨p, hp, by have := Finset.mem_range.1 hi; omega, Or.inr hpB⟩

end Levels

/-- **The two sides of an edge do not meet.**  Let `a b` be an edge, `p` a path from `a`
not starting with the step to `b`, and `q` a path from `b` not starting with the step to `a`.
If `p` and `q` end at the same vertex, there is a cycle of length `≤ |p| + |q| + 1`. -/
theorem false_of_paths_from_edge {g : ℕ}
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → g ≤ c.length)
    {a b x : V} (hab : G.Adj a b) {p : G.Walk a x} {q : G.Walk b x}
    (hp : p.IsPath) (hq : q.IsPath) (hpb : p.getVert 1 ≠ b) (hqa : q.getVert 1 ≠ a)
    (hlen : p.length + q.length + 1 < g) : False := by
  classical
  by_cases ha : a ∈ q.support
  · -- the part of `q` from `b` to `a` and the edge `b a` are two paths
    have hq' := hq.takeUntil ha
    have he := isPath_edge hab.symm
    by_cases hEq : q.takeUntil a ha = SimpleGraph.Walk.cons hab.symm SimpleGraph.Walk.nil
    · apply hqa
      have h1 : (q.takeUntil a ha).getVert 1 = q.getVert 1 :=
        SimpleGraph.Walk.getVert_takeUntil ha (by rw [hEq]; simp)
      rw [← h1, hEq]
      simp
    · obtain ⟨y, c, hc, hcl⟩ := exists_isCycle_of_two_paths hq' he hEq
      have h1 := hg y c hc
      have h2 := q.length_takeUntil_le_length ha
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hcl
      omega
  · -- `p` and `a b q` are two paths
    have hp' : (SimpleGraph.Walk.cons hab q).IsPath := hq.cons ha
    have hne : p ≠ SimpleGraph.Walk.cons hab q := by
      intro hpq
      apply hpb
      rw [hpq]
      simp
    obtain ⟨y, c, hc, hcl⟩ := exists_isCycle_of_two_paths hp hp' hne
    have h1 := hg y c hc
    simp only [SimpleGraph.Walk.length_cons] at hcl
    omega

section Main

variable [Fintype V] [DecidableRel G.Adj]

/-- **Moore bound, odd girth.**  Let `G` be a simple graph on a nonempty finite vertex type
in which every vertex has degree at least `d + 1` and every cycle has length at least
`2 h + 1` (an acyclic graph is allowed: the hypothesis is then empty).  Then `G` has at least
`1 + (d + 1) * (1 + d + ⋯ + d ^ (h - 1))` vertices. -/
theorem moore_odd [Nonempty V] {d h : ℕ} (hdeg : ∀ v, d + 1 ≤ G.degree v)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * h + 1 ≤ c.length) :
    1 + (d + 1) * ∑ i ∈ range h, d ^ i ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := card_tree_ge hdeg hg v (G.neighborFinset v)
    (fun x hx => (G.mem_neighborFinset v x).1 hx) h (by omega)
  have h2 : (tree G v (G.neighborFinset v) h).card ≤ Fintype.card V := Finset.card_le_univ _
  have h3 : d + 1 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact hdeg v
  calc 1 + (d + 1) * ∑ i ∈ range h, d ^ i
      ≤ 1 + (G.neighborFinset v).card * ∑ i ∈ range h, d ^ i :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) 1
    _ ≤ (tree G v (G.neighborFinset v) h).card := h1
    _ ≤ Fintype.card V := h2

/-- **Moore bound, even girth.**  Let `G` be a simple graph on a nonempty finite vertex type
in which every vertex has degree at least `d + 1` and every cycle has length at least `2 h`
(an acyclic graph is allowed).  Then `G` has at least `2 * (1 + d + ⋯ + d ^ (h - 1))`
vertices.  No side condition on `h` is needed: for `h = 0` the bound is `0`, and for
`h ≥ 1` the edge to count around exists because `V` is nonempty and degrees are `≥ 1`. -/
theorem moore_even [Nonempty V] {d h : ℕ} (hdeg : ∀ v, d + 1 ≤ G.degree v)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * h ≤ c.length) :
    2 * ∑ i ∈ range h, d ^ i ≤ Fintype.card V := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  obtain ⟨a⟩ := ‹Nonempty V›
  have hda := hdeg a
  rw [← G.card_neighborFinset_eq_degree] at hda
  obtain ⟨b, hb⟩ : (G.neighborFinset a).Nonempty := Finset.card_pos.1 (by omega)
  have hab : G.Adj a b := (G.mem_neighborFinset a b).1 hb
  have hdb := hdeg b
  rw [← G.card_neighborFinset_eq_degree] at hdb
  have hBa : ∀ x ∈ (G.neighborFinset a).erase b, G.Adj a x := fun x hx =>
    (G.mem_neighborFinset a x).1 (Finset.mem_of_mem_erase hx)
  have hBb : ∀ x ∈ (G.neighborFinset b).erase a, G.Adj b x := fun x hx =>
    (G.mem_neighborFinset b x).1 (Finset.mem_of_mem_erase hx)
  have hTa := card_tree_ge hdeg hg a _ hBa k (by omega)
  have hTb := card_tree_ge hdeg hg b _ hBb k (by omega)
  have hcBa : d ≤ ((G.neighborFinset a).erase b).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset a) (a := b)
    omega
  have hcBb : d ≤ ((G.neighborFinset b).erase a).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset b) (a := a)
    omega
  -- a path in the tree at `r` avoiding the first step to `s ≠ r`
  have hfirst : ∀ {r s x : V} (_ : r ≠ s) {p : G.Walk r x},
      (p.length = 0 ∨ p.getVert 1 ∈ (G.neighborFinset r).erase s) → p.getVert 1 ≠ s := by
    intro r s x hrs p hp
    rcases hp with h0 | h1
    · rw [p.getVert_of_length_le (by omega), ← SimpleGraph.Walk.eq_of_length_eq_zero h0]
      exact hrs
    · exact Finset.ne_of_mem_erase h1
  have hdisj : Disjoint (tree G a ((G.neighborFinset a).erase b) k)
      (tree G b ((G.neighborFinset b).erase a) k) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    obtain ⟨p, hp, hpl, hpB⟩ := exists_path_of_mem_tree hxa
    obtain ⟨q, hq, hql, hqB⟩ := exists_path_of_mem_tree hxb
    exact false_of_paths_from_edge hg hab hp hq (hfirst hab.ne hpB) (hfirst hab.ne' hqB)
      (by omega)
  have hsum : ∑ i ∈ range (k + 1), d ^ i = 1 + d * ∑ i ∈ range k, d ^ i := by
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp [pow_succ, mul_comm]
  calc 2 * ∑ i ∈ range (k + 1), d ^ i
      = (1 + d * ∑ i ∈ range k, d ^ i) + (1 + d * ∑ i ∈ range k, d ^ i) := by
        rw [hsum]; ring
    _ ≤ (1 + ((G.neighborFinset a).erase b).card * ∑ i ∈ range k, d ^ i)
          + (1 + ((G.neighborFinset b).erase a).card * ∑ i ∈ range k, d ^ i) :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcBa) 1)
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcBb) 1)
    _ ≤ (tree G a ((G.neighborFinset a).erase b) k).card
          + (tree G b ((G.neighborFinset b).erase a) k).card := Nat.add_le_add hTa hTb
    _ = (tree G a ((G.neighborFinset a).erase b) k
          ∪ tree G b ((G.neighborFinset b).erase a) k).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- `moore_odd` with the hypothesis on cycles written as `2 h + 1 ≤ G.egirth`. -/
theorem moore_odd_egirth [Nonempty V] {d h : ℕ} (hdeg : ∀ v, d + 1 ≤ G.degree v)
    (hg : ((2 * h + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    1 + (d + 1) * ∑ i ∈ range h, d ^ i ≤ Fintype.card V :=
  moore_odd hdeg fun x c hc => by exact_mod_cast SimpleGraph.le_egirth.1 hg x c hc

/-- `moore_even` with the hypothesis on cycles written as `2 h ≤ G.egirth`. -/
theorem moore_even_egirth [Nonempty V] {d h : ℕ} (hdeg : ∀ v, d + 1 ≤ G.degree v)
    (hg : ((2 * h : ℕ) : ℕ∞) ≤ G.egirth) :
    2 * ∑ i ∈ range h, d ^ i ≤ Fintype.card V :=
  moore_even hdeg fun x c hc => by exact_mod_cast SimpleGraph.le_egirth.1 hg x c hc

/-! ### Closed forms -/

theorem sum_two_pow (h : ℕ) : ∑ i ∈ range h, 2 ^ i = 2 ^ h - 1 := by
  induction h with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Finset.sum_range_succ, ih, pow_succ]
    omega

theorem two_mul_sum_three_pow (h : ℕ) : 2 * ∑ i ∈ range h, 3 ^ i = 3 ^ h - 1 := by
  induction h with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    omega

/-- Minimum degree 3, every cycle of length `≥ 2 h + 1`: at least `1 + 3 (2 ^ h - 1)`
vertices (`4, 10, 22, 46, …` for girth `3, 5, 7, 9, …`). -/
theorem moore_cubic_odd [Nonempty V] {h : ℕ} (hdeg : ∀ v, 3 ≤ G.degree v)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * h + 1 ≤ c.length) :
    1 + 3 * (2 ^ h - 1) ≤ Fintype.card V := by
  have h1 := moore_odd (d := 2) hdeg hg
  rwa [sum_two_pow] at h1

/-- Minimum degree 3, every cycle of length `≥ 2 h`: at least `2 (2 ^ h - 1)` vertices
(`6, 14, 30, 62, …` for girth `4, 6, 8, 10, …`). -/
theorem moore_cubic_even [Nonempty V] {h : ℕ} (hdeg : ∀ v, 3 ≤ G.degree v)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * h ≤ c.length) :
    2 * (2 ^ h - 1) ≤ Fintype.card V := by
  have h1 := moore_even (d := 2) hdeg hg
  rwa [sum_two_pow] at h1

/-- Minimum degree 4, every cycle of length `≥ 2 h + 1`: at least `1 + 2 (3 ^ h - 1)`
vertices (`5, 17, 53, 161, …` for girth `3, 5, 7, 9, …`). -/
theorem moore_quartic_odd [Nonempty V] {h : ℕ} (hdeg : ∀ v, 4 ≤ G.degree v)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * h + 1 ≤ c.length) :
    1 + 2 * (3 ^ h - 1) ≤ Fintype.card V := by
  have h1 := moore_odd (d := 3) hdeg hg
  have h2 := two_mul_sum_three_pow h
  omega

/-- Minimum degree 4, every cycle of length `≥ 2 h`: at least `3 ^ h - 1` vertices
(`8, 26, 80, 242, …` for girth `4, 6, 8, 10, …`). -/
theorem moore_quartic_even [Nonempty V] {h : ℕ} (hdeg : ∀ v, 4 ≤ G.degree v)
    (hg : ∀ (x : V) (c : G.Walk x x), c.IsCycle → 2 * h ≤ c.length) :
    3 ^ h - 1 ≤ Fintype.card V := by
  have h1 := moore_even (d := 3) hdeg hg
  rwa [two_mul_sum_three_pow] at h1

/-! ### Contrapositive: few vertices force a short cycle -/

/-- If all degrees are `≥ d + 1` and `|V| < 1 + (d + 1) (1 + d + ⋯ + d ^ (h - 1))`, there is
a cycle of length `≤ 2 h`. -/
theorem exists_cycle_le_of_card_lt_odd [Nonempty V] {d h : ℕ}
    (hdeg : ∀ v, d + 1 ≤ G.degree v)
    (hcard : Fintype.card V < 1 + (d + 1) * ∑ i ∈ range h, d ^ i) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ 2 * h := by
  by_contra hcon
  push Not at hcon
  have h1 := moore_odd hdeg fun x c hc => hcon x c hc
  omega

/-- If all degrees are `≥ d + 1` and `|V| < 2 (1 + d + ⋯ + d ^ (h - 1))`, there is a cycle
of length `< 2 h`, i.e. `≤ 2 h - 1`. -/
theorem exists_cycle_lt_of_card_lt_even [Nonempty V] {d h : ℕ}
    (hdeg : ∀ v, d + 1 ≤ G.degree v)
    (hcard : Fintype.card V < 2 * ∑ i ∈ range h, d ^ i) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length < 2 * h := by
  by_contra hcon
  push Not at hcon
  have h1 := moore_even hdeg fun x c hc => hcon x c hc
  omega

/-- Minimum degree 3 and fewer than `1 + 3 (2 ^ h - 1)` vertices: a cycle of length `≤ 2 h`. -/
theorem exists_cycle_le_of_card_lt_cubic_odd [Nonempty V] {h : ℕ}
    (hdeg : ∀ v, 3 ≤ G.degree v) (hcard : Fintype.card V < 1 + 3 * (2 ^ h - 1)) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ 2 * h :=
  exists_cycle_le_of_card_lt_odd (d := 2) hdeg (by rwa [sum_two_pow])

/-- Minimum degree 3 and fewer than `2 (2 ^ h - 1)` vertices: a cycle of length `< 2 h`. -/
theorem exists_cycle_lt_of_card_lt_cubic_even [Nonempty V] {h : ℕ}
    (hdeg : ∀ v, 3 ≤ G.degree v) (hcard : Fintype.card V < 2 * (2 ^ h - 1)) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length < 2 * h :=
  exists_cycle_lt_of_card_lt_even (d := 2) hdeg (by rwa [sum_two_pow])

/-- Minimum degree 4 and fewer than `1 + 2 (3 ^ h - 1)` vertices: a cycle of length `≤ 2 h`. -/
theorem exists_cycle_le_of_card_lt_quartic_odd [Nonempty V] {h : ℕ}
    (hdeg : ∀ v, 4 ≤ G.degree v) (hcard : Fintype.card V < 1 + 2 * (3 ^ h - 1)) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ 2 * h :=
  exists_cycle_le_of_card_lt_odd (d := 3) hdeg (by
    have h2 := two_mul_sum_three_pow h
    omega)

/-- Minimum degree 4 and fewer than `3 ^ h - 1` vertices: a cycle of length `< 2 h`. -/
theorem exists_cycle_lt_of_card_lt_quartic_even [Nonempty V] {h : ℕ}
    (hdeg : ∀ v, 4 ≤ G.degree v) (hcard : Fintype.card V < 3 ^ h - 1) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length < 2 * h :=
  exists_cycle_lt_of_card_lt_even (d := 3) hdeg (by rwa [two_mul_sum_three_pow])

end Main

end QEDVerify.Moore

#print axioms QEDVerify.Moore.exists_isCycle_of_two_paths
#print axioms QEDVerify.Moore.moore_odd
#print axioms QEDVerify.Moore.moore_even
#print axioms QEDVerify.Moore.moore_odd_egirth
#print axioms QEDVerify.Moore.moore_even_egirth
#print axioms QEDVerify.Moore.moore_cubic_odd
#print axioms QEDVerify.Moore.moore_cubic_even
#print axioms QEDVerify.Moore.moore_quartic_odd
#print axioms QEDVerify.Moore.moore_quartic_even
#print axioms QEDVerify.Moore.exists_cycle_le_of_card_lt_odd
#print axioms QEDVerify.Moore.exists_cycle_lt_of_card_lt_even
#print axioms QEDVerify.Moore.exists_cycle_le_of_card_lt_cubic_odd
#print axioms QEDVerify.Moore.exists_cycle_lt_of_card_lt_cubic_even
#print axioms QEDVerify.Moore.exists_cycle_le_of_card_lt_quartic_odd
#print axioms QEDVerify.Moore.exists_cycle_lt_of_card_lt_quartic_even
