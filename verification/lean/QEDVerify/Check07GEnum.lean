/-
Adapted for `check07g` (code25) from `Check07Enum.lean`: namespace
`QEDVerify.Check07.G`, `checkInput` -> `checkInputG` (`Check07GDef.lean`), `check07_` -> `check07g_`;
The text below is otherwise that of `Check07Enum.lean`.
-/
/-
Soundness of `check07`, part 4: the root enumeration reaches every chordless polygon up to the
fibre shift, and hands its canonical name to the growth phase.
Ported from `Check06Enum.lean` without change (the column degree does not occur here).
-/
import QEDVerify.Check07GShift

namespace QEDVerify.Check07.G

open Finset QEDVerify QEDVerify.Code06

/-! ### Unfolding the executable functions -/

theorem allM_cons {α U : Type} (g : α → U → Bool × U) (b : α) (l : List α) (u : U) :
    allM g (b :: l) u = if (g b u).1 then allM g l (g b u).2 else (false, (g b u).2) := rfl

/-- If the sequential conjunction succeeds, every member was run successfully from some state. -/
theorem allM_true {α U : Type} (g : α → U → Bool × U) :
    ∀ (l : List α) (u : U), (allM g l u).1 = true → ∀ a ∈ l, ∃ u', (g a u').1 = true := by
  intro l
  induction l with
  | nil =>
    intro u _ a ha
    cases ha
  | cons b l ih =>
    intro u h a ha
    rw [allM_cons] at h
    by_cases hb : (g b u).1 = true
    · rw [ite_eq_left hb] at h
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact ⟨u, hb⟩
      · exact ih _ h a ha'
    · rw [ite_eq_right hb] at h
      cases h

/-- One step of `dfs`: what a successful run implies for a candidate `x` on a check `c`. -/
theorem dfs_step {U : Type} (vis : List ℕ → U → Bool × U) (cx : Ctx) (d : Array ℕ)
    (gmax root fuel tail : ℕ) (rest : List ℕ) (last : Option ℕ) (u : U) (c x : ℕ)
    (hc : c ∈ nextChecks cx tail last) (hx : x ∈ cx.row c)
    (h : (dfs vis cx d gmax root fuel (tail :: rest) last u).1 = true) :
    (stepKind cx d gmax root (tail :: rest) c x = 1 → ∀ f, fuel = f + 1 →
        ∃ u', (dfs vis cx d gmax root f (x :: tail :: rest) (some c) u').1 = true) ∧
      (stepKind cx d gmax root (tail :: rest) c x = 2 →
        ∃ u', (vis (x :: tail :: rest) u').1 = true) := by
  rw [dfs] at h
  obtain ⟨u1, h1⟩ := allM_true _ _ _ h c hc
  obtain ⟨u2, h2⟩ := allM_true _ _ _ h1 x hx
  constructor
  · intro hk f hf
    subst hf
    rw [hk] at h2
    exact ⟨u2, h2⟩
  · intro hk
    rw [hk] at h2
    exact ⟨u2, h2⟩

theorem expand1_st_cons (cx : Ctx) (d : Array ℕ) (gmax root tail : ℕ) (rest : List ℕ)
    (last : Option ℕ) :
    expand1 cx d gmax (.st root (tail :: rest) last) =
      (nextChecks cx tail last).flatMap (fun c => (cx.row c).filterMap (fun x =>
        match stepKind cx d gmax root (tail :: rest) c x with
        | 0 => none
        | 1 => if (tail :: rest).length + 1 < gmax then
            some (.st root (x :: tail :: rest) (some c)) else none
        | _ => some (.poly (x :: tail :: rest)))) := rfl

theorem mem_expand1_one (cx : Ctx) (d : Array ℕ) (gmax root tail : ℕ) (rest : List ℕ)
    (last : Option ℕ) (c x : ℕ) (hc : c ∈ nextChecks cx tail last) (hx : x ∈ cx.row c)
    (hs : stepKind cx d gmax root (tail :: rest) c x = 1)
    (hlen : (tail :: rest).length + 1 < gmax) :
    Job.st root (x :: tail :: rest) (some c) ∈ expand1 cx d gmax (.st root (tail :: rest) last) := by
  rw [expand1_st_cons, List.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨x, hx, ?_⟩
  rw [hs]
  show (if (tail :: rest).length + 1 < gmax then
    some (Job.st root (x :: tail :: rest) (some c)) else none) = some _
  rw [ite_eq_left hlen]

theorem mem_expand1_two (cx : Ctx) (d : Array ℕ) (gmax root tail : ℕ) (rest : List ℕ)
    (last : Option ℕ) (c x : ℕ) (hc : c ∈ nextChecks cx tail last) (hx : x ∈ cx.row c)
    (hs : stepKind cx d gmax root (tail :: rest) c x = 2) :
    Job.poly (x :: tail :: rest) ∈ expand1 cx d gmax (.st root (tail :: rest) last) := by
  rw [expand1_st_cons, List.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨x, hx, ?_⟩
  rw [hs]
  rfl

/-- The vertex tests of `stepKind` pass and no other row of `x` meets the path: extension. -/
theorem stepKind_one (cx : Ctx) (d : Array ℕ) (gmax root : ℕ) (path : List ℕ) (c x : ℕ)
    (h1 : x ≠ root) (h2 : x ∉ path) (h3 : root / cx.m ≤ x / cx.m)
    (h4 : path.length + 1 + (d.getD x 0 - 1) ≤ gmax)
    (hf : (cx.colOf x).filter (fun a => a != c && path.any (fun y => memRow cx a y)) = []) :
    stepKind cx d gmax root path c x = 1 := by
  have hcond : ¬ ((x == root || path.contains x || decide (x / cx.m < root / cx.m) ||
      decide (gmax < path.length + 1 + (d.getD x 0 - 1))) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq]
    rintro (((h | h) | h) | h)
    · exact h1 h
    · exact h2 h
    · omega
    · omega
  unfold stepKind
  rw [ite_eq_right hcond, hf]

/-- The vertex tests pass and exactly one other row of `x` meets the path, at the root only:
the polygon closes. -/
theorem stepKind_two (cx : Ctx) (d : Array ℕ) (gmax root : ℕ) (path : List ℕ) (c x a : ℕ)
    (h1 : x ≠ root) (h2 : x ∉ path) (h3 : root / cx.m ≤ x / cx.m)
    (h4 : path.length + 1 + (d.getD x 0 - 1) ≤ gmax)
    (hf : (cx.colOf x).filter (fun a => a != c && path.any (fun y => memRow cx a y)) = [a])
    (hclose : (memRow cx a root && path.all (fun y => !memRow cx a y || y == root) &&
      decide (2 ≤ path.length)) = true) :
    stepKind cx d gmax root path c x = 2 := by
  have hcond : ¬ ((x == root || path.contains x || decide (x / cx.m < root / cx.m) ||
      decide (gmax < path.length + 1 + (d.getD x 0 - 1))) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq]
    rintro (((h | h) | h) | h)
    · exact h1 h
    · exact h2 h
    · omega
    · omega
  unfold stepKind
  rw [ite_eq_right hcond, hf]
  show (if (memRow cx a root && path.all (fun y => !memRow cx a y || y == root) &&
      decide (2 ≤ path.length)) = true then 2 else 0) = 2
  rw [ite_eq_left hclose]

/-- A list without repetitions in which exactly `a` satisfies the predicate filters to `[a]`. -/
theorem filter_singleton (p : ℕ → Bool) (a : ℕ) (l : List ℕ) (hl : l.Nodup) (ha : a ∈ l)
    (hp : ∀ b ∈ l, (p b = true ↔ b = a)) : l.filter p = [a] := by
  have h1 : l.filter p = l.filter (· == a) := by
    apply List.filter_congr
    intro b hb
    rw [Bool.eq_iff_iff, hp b hb, beq_iff_eq]
  rw [h1, List.filter_beq, List.count_eq_one_of_mem hl ha]
  rfl

/-! ### The column table and the distance table -/

section Dict

variable {f : CodeFile} {sec : Sec}

theorem mem_colOf (hin : InputOK f sec) (x : Fin f.n) (a : ℕ) :
    a ∈ (mkCtx f sec).colOf x.val ↔ ∃ h : a < (checks f sec).length, x ∈ rowsC f sec ⟨a, h⟩ := by
  rw [hin.col_iff x.val x.isLt a]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, mem_rowsC.2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, mem_rowsC.1 h2⟩

theorem mem_colOf_fin (hin : InputOK f sec) (x : Fin f.n) (a : Fin (checks f sec).length) :
    a.val ∈ (mkCtx f sec).colOf x.val ↔ x ∈ rowsC f sec a := by
  rw [mem_colOf hin]
  constructor
  · rintro ⟨_, h2⟩
    exact h2
  · intro h
    exact ⟨a.isLt, h⟩

theorem memRow_fin (hin : InputOK f sec) (x : Fin f.n) (a : Fin (checks f sec).length) :
    memRow (mkCtx f sec) a.val x.val = true ↔ x ∈ rowsC f sec a := by
  unfold memRow
  rw [List.contains_iff_mem, mem_colOf_fin hin]

theorem getD_zero_of_getD_one {d : Array ℕ} {r : ℕ} (h : (d.getD r 1 == 0) = true) :
    d.getD r 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?] at h ⊢
  cases hv : d[r]? with
  | none =>
    rw [hv] at h
    simp at h
  | some v =>
    rw [hv] at h
    simpa using h

theorem getD_replicate_zero (n x : ℕ) : (Array.replicate n 0).getD x 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **Step 1.**  The verified distance table is a lower bound for the length of every walk of the
qubit graph to the root. -/
theorem distTable_le (hin : InputOK f sec) (r : Fin f.n) :
    ∀ (x : Fin f.n) (w : (qubitGraph (rowsC f sec) univ).Walk x r),
      (distTable (mkCtx f sec) r.val).getD x.val 0 ≤ w.length := by
  by_cases hok : distOK (mkCtx f sec) r.val (bfs (mkCtx f sec) r.val) = true
  · have hd : distTable (mkCtx f sec) r.val = bfs (mkCtx f sec) r.val := by
      show (if distOK (mkCtx f sec) r.val (bfs (mkCtx f sec) r.val) = true then
        bfs (mkCtx f sec) r.val else Array.replicate (mkCtx f sec).n 0) = _
      rw [ite_eq_left hok]
    rw [hd]
    generalize bfs (mkCtx f sec) r.val = d at hok
    unfold distOK at hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨h0, hall⟩ := hok
    have h0' : d.getD r.val 0 = 0 := getD_zero_of_getD_one h0
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    have hstep : ∀ (x y : Fin f.n) (i : Fin (checks f sec).length),
        x ∈ rowsC f sec i → y ∈ rowsC f sec i → d.getD x.val 0 ≤ d.getD y.val 0 + 1 := by
      intro x y i hx hy
      exact hall x.val (List.mem_range.2 x.isLt) i.val ((mem_colOf_fin hin x i).2 hx) y.val
        (mem_rowsC.1 hy)
    clear hd h0 hall
    intro x w
    induction w with
    | nil =>
      rw [h0']
      exact Nat.zero_le _
    | @cons a b c hadj w ih =>
      have hadj' : a ≠ b ∧ a ∈ univ ∧ b ∈ univ ∧
          ∃ i, a ∈ rowsC f sec i ∧ b ∈ rowsC f sec i := hadj
      obtain ⟨-, -, -, i, hi1, hi2⟩ := hadj'
      have h1 := hstep a b i hi1 hi2
      have h2 := ih h0'
      rw [SimpleGraph.Walk.length_cons]
      omega
  · have hd : distTable (mkCtx f sec) r.val = Array.replicate (mkCtx f sec).n 0 := by
      show (if distOK (mkCtx f sec) r.val (bfs (mkCtx f sec) r.val) = true then
        bfs (mkCtx f sec) r.val else Array.replicate (mkCtx f sec).n 0) = _
      rw [ite_eq_right hok]
    intro x w
    rw [hd, getD_replicate_zero]
    exact Nat.zero_le _

end Dict

/-! ### Paths along a polygon -/

/-- The path after `i` steps along `q`, as qubit numbers, most recent qubit first. -/
def pth {n : ℕ} (q : ℕ → Fin n) (i : ℕ) : List ℕ := (pathTo q i).map Fin.val

theorem pth_succ {n : ℕ} (q : ℕ → Fin n) (i : ℕ) : pth q (i + 1) = (q i).val :: pth q i := rfl

theorem length_pth {n : ℕ} (q : ℕ → Fin n) (i : ℕ) : (pth q i).length = i := by
  unfold pth
  rw [List.length_map, length_pathTo]

theorem mem_pth {n : ℕ} {q : ℕ → Fin n} {i y : ℕ} :
    y ∈ pth q i ↔ ∃ j, j < i ∧ y = (q j).val := by
  unfold pth
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_pathTo.1 hz
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨q j, mem_pathTo.2 ⟨j, hj, rfl⟩, rfl⟩

section Poly

variable {f : CodeFile} {sec : Sec} {k gmax : ℕ} {q : ℕ → Fin f.n}
  {cc : ℕ → Fin (checks f sec).length}

/-- The four vertex tests of `stepKind` along a rooted polygon. -/
theorem poly_tests (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc) (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m)
    {j : ℕ} (hj : j + 1 < k) :
    (q (j + 1)).val ≠ (q 0).val ∧ (q (j + 1)).val ∉ pth q (j + 1) ∧
      (q 0).val / (mkCtx f sec).m ≤ (q (j + 1)).val / (mkCtx f sec).m ∧
      (pth q (j + 1)).length + 1 +
        ((distTable (mkCtx f sec) (q 0).val).getD (q (j + 1)).val 0 - 1) ≤ gmax := by
  refine ⟨?_, ?_, hfib _ hj, ?_⟩
  · intro h
    have h1 := hpoly.inj (j + 1) hj 0 (by omega) (Fin.ext h)
    omega
  · intro h
    obtain ⟨t, ht, hqt⟩ := mem_pth.1 h
    have h1 := hpoly.inj (j + 1) hj t (by omega) (Fin.ext hqt)
    omega
  · obtain ⟨w, hw⟩ := hpoly.exists_return_walk (k - (j + 1)) (j + 1) (by omega) (by omega)
    have h1 := distTable_le hin (q 0) (q (j + 1)) w
    rw [length_pth]
    omega

/-- A row of `q (j+1)` other than `cc j` that meets the path exists only at the closing step and
is `cc (j+1)`. -/
theorem poly_filter_pred (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    {j : ℕ} (hj : j + 1 < k) (a : ℕ) (ha : a ∈ (mkCtx f sec).colOf (q (j + 1)).val)
    (hp : (a != (cc j).val && (pth q (j + 1)).any (fun y => memRow (mkCtx f sec) a y)) = true) :
    j + 2 = k ∧ a = (cc (j + 1)).val := by
  rw [Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hp
  obtain ⟨hne, y, hy, hmem⟩ := hp
  obtain ⟨t, ht, rfl⟩ := mem_pth.1 hy
  obtain ⟨ha', hqi⟩ := (mem_colOf hin (q (j + 1)) a).1 ha
  have hqt := (memRow_fin hin (q t) ⟨a, ha'⟩).1 hmem
  have h := hpoly.step_rows (i := j + 1) (j := t) (by omega) hj ht (a := ⟨a, ha'⟩)
    (by rw [Nat.add_sub_cancel]; exact fun h => hne (congrArg Fin.val h)) hqi hqt
  have e : k - 1 = j + 1 := by omega
  refine ⟨by omega, ?_⟩
  have h2 := h.2.2
  rw [e] at h2
  exact congrArg Fin.val h2

/-- **Step 2, inner step.**  Appending `q (j+1)` to the path `q j, …, q 0` extends it. -/
theorem stepKind_poly_mid (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m)
    {j : ℕ} (hj : j + 2 < k) :
    stepKind (mkCtx f sec) (distTable (mkCtx f sec) (q 0).val) gmax (q 0).val (pth q (j + 1))
      (cc j).val (q (j + 1)).val = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := poly_tests hin hpoly hk hfib (by omega : j + 1 < k)
  apply stepKind_one _ _ _ _ _ _ _ h1 h2 h3 h4
  rw [List.filter_eq_nil_iff]
  intro a ha hp
  have h5 := poly_filter_pred hin hpoly (by omega) a ha hp
  omega

/-- **Step 2, closing step.**  Appending the last qubit closes the polygon. -/
theorem stepKind_poly_last (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m)
    {j : ℕ} (hj : j + 2 = k) :
    stepKind (mkCtx f sec) (distTable (mkCtx f sec) (q 0).val) gmax (q 0).val (pth q (j + 1))
      (cc j).val (q (j + 1)).val = 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := poly_tests hin hpoly hk hfib (by omega : j + 1 < k)
  have h3k := hpoly.three
  have hroot : q 0 ∈ rowsC f sec (cc (j + 1)) := by
    have h := hpoly.mem_right (j + 1) (by omega)
    rwa [show j + 1 + 1 = k from by omega, Nat.mod_self] at h
  apply stepKind_two _ _ _ _ _ _ _ (cc (j + 1)).val h1 h2 h3 h4
  · apply filter_singleton _ _ _ (hin.col_nodup _ (q (j + 1)).isLt)
      ((mem_colOf_fin hin (q (j + 1)) (cc (j + 1))).2 (hpoly.mem_left (j + 1) (by omega)))
    intro b hb
    constructor
    · intro hp
      exact (poly_filter_pred hin hpoly (by omega) b hb hp).2
    · intro hb'
      subst hb'
      rw [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
      refine ⟨fun h => ?_, (q 0).val, mem_pth.2 ⟨0, by omega, rfl⟩,
        (memRow_fin hin (q 0) (cc (j + 1))).2 hroot⟩
      have h5 := hpoly.rows_inj (j + 1) (by omega) j (by omega) (Fin.ext h)
      omega
  · rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨(memRow_fin hin (q 0) (cc (j + 1))).2 hroot, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_pth.1 hy
      rw [Bool.or_eq_true]
      by_cases hm : memRow (mkCtx f sec) (cc (j + 1)).val (q t).val = true
      · right
        have hqt := (memRow_fin hin (q t) (cc (j + 1))).1 hm
        rcases hpoly.only (cc (j + 1)) (j + 1) (by omega) t (by omega) (by omega)
          (hpoly.mem_left (j + 1) (by omega)) hqt with ⟨-, h6⟩ | ⟨h6, -⟩
        · rw [show j + 1 + 1 = k from by omega, Nat.mod_self] at h6
          subst h6
          rw [beq_iff_eq]
        · have h7 := hpoly.rows_inj (j + 1) (by omega) t (by omega) h6
          omega
      · left
        rw [Bool.not_eq_true] at hm
        rw [hm]
        rfl
    · rw [length_pth]
      exact decide_eq_true (by omega)

theorem nextChecks_poly (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    {j : ℕ} (hj : j < k) :
    (cc j).val ∈ nextChecks (mkCtx f sec) (q j).val (lastOf (fun t => (cc t).val) j) := by
  unfold nextChecks
  rw [List.mem_filter]
  refine ⟨(mem_colOf_fin hin (q j) (cc j)).2 (hpoly.mem_left j hj), ?_⟩
  cases j with
  | zero =>
    show (some (cc 0).val != none) = true
    rw [bne_iff_ne]
    intro h
    cases h
  | succ j' =>
    show (some (cc (j' + 1)).val != some (cc j').val) = true
    rw [bne_iff_ne]
    intro h
    have h1 := hpoly.rows_inj (j' + 1) hj j' (by omega) (Fin.ext (Option.some.inj h))
    omega

theorem row_poly (hpoly : IsPolygon (rowsC f sec) k q cc) {j : ℕ} (hj : j + 1 < k) :
    (q (j + 1)).val ∈ (mkCtx f sec).row (cc j).val := by
  have h1 := hpoly.mem_right j (by omega)
  rw [Nat.mod_eq_of_lt hj] at h1
  exact mem_rowsC.1 h1

/-- **Step 3.**  A successful run of `dfs` from a state on a rooted polygon visits the polygon. -/
theorem dfs_poly {U : Type} (vis : List ℕ → U → Bool × U) (hin : InputOK f sec)
    (hpoly : IsPolygon (rowsC f sec) k q cc) (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m) :
    ∀ (n j fuel : ℕ) (u : U), j + 2 + n = k → n ≤ fuel →
      (dfs vis (mkCtx f sec) (distTable (mkCtx f sec) (q 0).val) gmax (q 0).val fuel
        (pth q (j + 1)) (lastOf (fun t => (cc t).val) j) u).1 = true →
      ∃ u', (vis (pth q k) u').1 = true := by
  intro n
  induction n with
  | zero =>
    intro j fuel u hjk _ h
    rw [pth_succ] at h
    have hs := dfs_step vis (mkCtx f sec) _ gmax (q 0).val fuel (q j).val (pth q j) _ u
      (cc j).val (q (j + 1)).val (nextChecks_poly hin hpoly (by omega)) (row_poly hpoly (by omega)) h
    obtain ⟨u', hu'⟩ := hs.2 (stepKind_poly_last hin hpoly hk hfib (by omega))
    refine ⟨u', ?_⟩
    have e : pth q k = (q (j + 1)).val :: (q j).val :: pth q j := by
      rw [← hjk]
      rfl
    rw [e]
    exact hu'
  | succ n ih =>
    intro j fuel u hjk hfuel h
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rw [pth_succ] at h
    have hs := dfs_step vis (mkCtx f sec) _ gmax (q 0).val (f' + 1) (q j).val (pth q j) _ u
      (cc j).val (q (j + 1)).val (nextChecks_poly hin hpoly (by omega)) (row_poly hpoly (by omega)) h
    obtain ⟨u', hu'⟩ := hs.1 (stepKind_poly_mid hin hpoly hk hfib (by omega)) f' rfl
    exact ih (j + 1) f' u' (by omega) (by omega) hu'

/-- A job lies on the polygon: it is the closed polygon, or a state of the enumeration on it. -/
def OnPoly (q : ℕ → Fin f.n) (cc : ℕ → Fin (checks f sec).length) (k : ℕ) : Job → Prop
  | .poly p => p = pth q k
  | .st root path last => ∃ j, j + 2 ≤ k ∧ root = (q 0).val ∧ path = pth q (j + 1) ∧
      last = lastOf (fun t => (cc t).val) j

/-- **Step 4 (a).**  One expansion step keeps a job on the polygon. -/
theorem expand1_onPoly (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m)
    (job : Job) (hon : OnPoly q cc k job) :
    ∃ job' ∈ expand1 (mkCtx f sec) (distTable (mkCtx f sec) (q 0).val) gmax job,
      OnPoly q cc k job' := by
  cases job with
  | poly p => exact ⟨.poly p, List.mem_singleton.2 rfl, hon⟩
  | st root path last =>
    obtain ⟨j, hj, rfl, rfl, rfl⟩ := hon
    by_cases hlast : j + 2 = k
    · refine ⟨.poly ((q (j + 1)).val :: (q j).val :: pth q j), ?_, ?_⟩
      · exact mem_expand1_two (mkCtx f sec) _ gmax (q 0).val (q j).val (pth q j) _ (cc j).val
          (q (j + 1)).val (nextChecks_poly hin hpoly (by omega)) (row_poly hpoly (by omega))
          (stepKind_poly_last hin hpoly hk hfib hlast)
      · show (q (j + 1)).val :: (q j).val :: pth q j = pth q k
        rw [← hlast]
        rfl
    · refine ⟨.st (q 0).val ((q (j + 1)).val :: (q j).val :: pth q j) (some (cc j).val), ?_, ?_⟩
      · exact mem_expand1_one (mkCtx f sec) _ gmax (q 0).val (q j).val (pth q j) _ (cc j).val
          (q (j + 1)).val (nextChecks_poly hin hpoly (by omega)) (row_poly hpoly (by omega))
          (stepKind_poly_mid hin hpoly hk hfib (by omega))
          (by
            show (pth q (j + 1)).length + 1 < gmax
            rw [length_pth]
            omega)
      · exact ⟨j + 1, by omega, rfl, rfl, rfl⟩

/-- **Step 4 (b).**  `expandN` keeps a job on the polygon. -/
theorem expandN_onPoly (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m) :
    ∀ (D : ℕ) (js : List Job), (∃ job ∈ js, OnPoly q cc k job) →
      ∃ job ∈ expandN (mkCtx f sec) (distTable (mkCtx f sec) (q 0).val) gmax D js,
        OnPoly q cc k job := by
  intro D
  induction D with
  | zero =>
    intro js h
    exact h
  | succ D ih =>
    rintro js ⟨job, hjob, hon⟩
    obtain ⟨job', hjob', hon'⟩ := expand1_onPoly hin hpoly hk hfib job hon
    exact ih _ ⟨job', List.mem_flatMap.2 ⟨job, hjob, hjob'⟩, hon'⟩

/-- The frontier contains a job on every rooted polygon. -/
theorem frontier_onPoly (hin : InputOK f sec) (hpoly : IsPolygon (rowsC f sec) k q cc)
    (hk : k ≤ gmax) (hres : (q 0).val % (mkCtx f sec).m = 0)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m) (D : ℕ) :
    ∃ job ∈ frontier (mkCtx f sec) gmax D, OnPoly q cc k job := by
  have h3 := hpoly.three
  obtain ⟨job, hjob, hon⟩ := expandN_onPoly hin hpoly hk hfib D
    [.st (q 0).val [(q 0).val] none]
    ⟨_, List.mem_singleton.2 rfl, ⟨0, by omega, rfl, rfl, rfl⟩⟩
  refine ⟨job, ?_, hon⟩
  unfold frontier
  rw [List.mem_flatMap]
  refine ⟨(q 0).val / (mkCtx f sec).m, List.mem_range.2 ?_, ?_⟩
  · exact Nat.div_lt_div_of_lt_of_dvd hin.m_dvd (q 0).isLt
  · have e : (q 0).val / (mkCtx f sec).m * (mkCtx f sec).m = (q 0).val :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hres)
    show job ∈ expandN (mkCtx f sec)
      (distTable (mkCtx f sec) ((q 0).val / (mkCtx f sec).m * (mkCtx f sec).m)) gmax D
      [.st ((q 0).val / (mkCtx f sec).m * (mkCtx f sec).m)
        [(q 0).val / (mkCtx f sec).m * (mkCtx f sec).m] none]
    rw [e]
    exact hjob

/-- **Step 4 (c).**  A successful run of a job on the polygon visits the polygon. -/
theorem runJob_onPoly {U : Type} (vis : List ℕ → U → Bool × U) (hin : InputOK f sec)
    (hpoly : IsPolygon (rowsC f sec) k q cc) (hk : k ≤ gmax)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m)
    (job : Job) (hon : OnPoly q cc k job) (u : U)
    (h : (runJobG vis (mkCtx f sec) gmax job u).1 = true) :
    ∃ u', (vis (pth q k) u').1 = true := by
  cases job with
  | poly p =>
    have e : p = pth q k := hon
    subst e
    exact ⟨u, h⟩
  | st root path last =>
    obtain ⟨j, hj, rfl, rfl, rfl⟩ := hon
    have h' : (dfs vis (mkCtx f sec) (distTable (mkCtx f sec) (q 0).val) gmax (q 0).val
        (gmax - 1 - (pth q (j + 1)).length) (pth q (j + 1))
        (lastOf (fun t => (cc t).val) j) u).1 = true := h
    rw [length_pth] at h'
    exact dfs_poly vis hin hpoly hk hfib (k - (j + 2)) j _ u (by omega) (by omega) h'

/-- **Step 4.**  The property `P` holds for the path of every rooted polygon. -/
theorem P_of_rooted (hin : InputOK f sec) (D : ℕ) (P : List ℕ → Prop)
    (hjobs : ∀ job ∈ frontier (mkCtx f sec) gmax D, JobDone (mkCtx f sec) gmax P job)
    (hpoly : IsPolygon (rowsC f sec) k q cc)
    (hk : k ≤ gmax) (hres : (q 0).val % (mkCtx f sec).m = 0)
    (hfib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m) :
    P (pth q k) := by
  obtain ⟨job, hjob, hon⟩ := frontier_onPoly hin hpoly hk hres hfib D
  exact hjobs job hjob (pth q k)
    (fun U vis u h => runJob_onPoly vis hin hpoly hk hfib job hon u h)

end Poly

/-! ### Names of a polygon and the canonical one -/

/-- The name of the polygon `q`: its qubit numbers, root first. -/
def nameOf {n : ℕ} (q : ℕ → Fin n) (k : ℕ) : List ℕ := (List.range k).map (fun j => (q j).val)

theorem pth_reverse {n : ℕ} (q : ℕ → Fin n) (k : ℕ) : (pth q k).reverse = nameOf q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pth_succ, List.reverse_cons, ih]
    unfold nameOf
    rw [List.range_succ, List.map_append]
    rfl

theorem length_nameOf {n : ℕ} (q : ℕ → Fin n) (k : ℕ) : (nameOf q k).length = k := by
  unfold nameOf
  rw [List.length_map, List.length_range]

theorem getD_nameOf {n : ℕ} (q : ℕ → Fin n) {k j : ℕ} (hj : j < k) :
    (nameOf q k).getD j 0 = (q j).val := by
  unfold nameOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem revName_nameOf {n : ℕ} (q : ℕ → Fin n) {k : ℕ} (hk : 0 < k) :
    revName (nameOf q k) k = nameOf (fun j => q ((k - j) % k)) k := by
  have e : nameOf (fun j => q ((k - j) % k)) k
      = (List.range k).map (fun j => (q ((k - j) % k)).val) := rfl
  rw [e]
  unfold revName
  apply List.map_congr_left
  intro j _
  exact getD_nameOf q (Nat.mod_lt _ hk)

theorem nameAt_nameOf {n : ℕ} (q : ℕ → Fin n) {k i : ℕ} (hi : i < k) (m : ℕ) :
    nameAt m (nameOf q k) k i = (List.range k).map (fun j =>
      (q ((i + j) % k)).val / m * m + ((q ((i + j) % k)).val + (m - (q i).val % m)) % m) := by
  unfold nameAt
  simp only [getD_nameOf q hi]
  apply List.map_congr_left
  intro j _
  simp only [getD_nameOf q (Nat.mod_lt (i + j) (by omega : 0 < k))]

/-- `isCanon` holds when no rotation of `L` or of its reverse that starts in the root's fibre has a
smaller key. -/
theorem isCanon_of_forall (cx : Ctx) (L : List ℕ)
    (h : ∀ i, i < L.length →
      (L.getD i 0 / cx.m = L.getD 0 0 / cx.m →
        nameKey cx L ≤ nameKey cx (nameAt cx.m L L.length i)) ∧
      ((revName L L.length).getD i 0 / cx.m = L.getD 0 0 / cx.m →
        nameKey cx L ≤ nameKey cx (nameAt cx.m (revName L L.length) L.length i))) :
    isCanon cx L = true := by
  unfold isCanon
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq, decide_eq_true_eq]
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  constructor
  · by_cases e : L.getD i 0 / cx.m = L.getD 0 0 / cx.m
    · exact Or.inr (h1 e)
    · exact Or.inl e
  · by_cases e : (revName L L.length).getD i 0 / cx.m = L.getD 0 0 / cx.m
    · exact Or.inr (h2 e)
    · exact Or.inl e

/-- If `L` is not canonical, a rotation of `L` or of its reverse that starts in the root's fibre
has a smaller key. -/
theorem exists_of_not_isCanon (cx : Ctx) (L : List ℕ) (h : ¬ isCanon cx L = true) :
    ∃ i, i < L.length ∧
      ((L.getD i 0 / cx.m = L.getD 0 0 / cx.m ∧
        nameKey cx (nameAt cx.m L L.length i) < nameKey cx L) ∨
      ((revName L L.length).getD i 0 / cx.m = L.getD 0 0 / cx.m ∧
        nameKey cx (nameAt cx.m (revName L L.length) L.length i) < nameKey cx L)) := by
  by_contra hno
  apply h
  apply isCanon_of_forall
  intro i hi
  constructor
  · intro e
    by_contra hlt
    exact hno ⟨i, hi, Or.inl ⟨e, Nat.lt_of_not_le hlt⟩⟩
  · intro e
    by_contra hlt
    exact hno ⟨i, hi, Or.inr ⟨e, Nat.lt_of_not_le hlt⟩⟩

/-- A rooted polygon: at most `gmax` qubits, numbered from a qubit of residue 0 in the least
fibre. -/
structure Rooted (f : CodeFile) (sec : Sec) (gmax k : ℕ) (q : ℕ → Fin f.n) : Prop where
  poly : ∃ cc, IsPolygon (rowsC f sec) k q cc
  le : k ≤ gmax
  res : (q 0).val % (mkCtx f sec).m = 0
  fib : ∀ i, i < k → (q 0).val / (mkCtx f sec).m ≤ (q i).val / (mkCtx f sec).m

section Canon

variable {f : CodeFile} {sec : Sec} {k gmax : ℕ} {q : ℕ → Fin f.n}

/-- A rooted polygon read from another qubit `q i` of the root's fibre and translated so that
`q i` gets residue 0 is a rooted polygon; its name is `nameAt`. -/
theorem exists_rot (hin : InputOK f sec) (hq : Rooted f sec gmax k q) {i : ℕ} (hi : i < k)
    (hfi : (q i).val / (mkCtx f sec).m = (q 0).val / (mkCtx f sec).m) :
    ∃ σ ∈ shiftG f sec, ∃ q' : ℕ → Fin f.n, Rooted f sec gmax k q' ∧
      nameOf q' k = nameAt (mkCtx f sec).m (nameOf q k) k i ∧
      (Finset.range k).image q' = ((Finset.range k).image q).map σ.toEmbedding := by
  obtain ⟨cc, hpoly⟩ := hq.poly
  have hm := hin.m_pos
  obtain ⟨m, hmdef⟩ : ∃ m, m = (mkCtx f sec).m := ⟨_, rfl⟩
  rw [← hmdef] at hm hfi ⊢
  obtain ⟨σ, hσ, hσv⟩ := exists_shiftG hin (m - (q i).val % m)
  rw [← hmdef] at hσv
  have hval : ∀ x : Fin f.n,
      (σ x).val = x.val / m * m + (x.val + (m - (q i).val % m)) % m := by
    intro x
    rw [hσv, shift_iterate hm]
  have hdiv : ∀ x : Fin f.n, (σ x).val / m = x.val / m := by
    intro x
    rw [hval, Nat.mul_comm (x.val / m) m, Nat.mul_add_div hm,
      Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]
  obtain ⟨cc', hpoly'⟩ := isPolygon_rot_map (shiftG_permutesRows hin σ hσ) hpoly i
  have h0 : (σ (q ((i + 0) % k))).val = (q i).val / m * m := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hi, hval]
    have h2 := Nat.mod_lt (q i).val hm
    have h3 := Nat.div_add_mod (q i).val m
    have h4 : (q i).val + (m - (q i).val % m) = m * ((q i).val / m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [h4, Nat.mul_mod_right, add_zero]
  refine ⟨σ, hσ, fun j => σ (q ((i + j) % k)), ⟨⟨cc', hpoly'⟩, hq.le, ?_, ?_⟩, ?_, ?_⟩
  · show (σ (q ((i + 0) % k))).val % (mkCtx f sec).m = 0
    rw [← hmdef, h0, Nat.mul_mod_left]
  · intro j hj
    show (σ (q ((i + 0) % k))).val / (mkCtx f sec).m ≤ (σ (q ((i + j) % k))).val / (mkCtx f sec).m
    rw [← hmdef, hdiv, hdiv, Nat.add_zero, Nat.mod_eq_of_lt hi, hfi]
    have h5 := hq.fib ((i + j) % k) (Nat.mod_lt _ (by omega))
    rw [← hmdef] at h5
    exact h5
  · rw [nameAt_nameOf q hi]
    unfold nameOf
    apply List.map_congr_left
    intro j _
    exact hval _
  · ext z
    rw [Finset.mem_map]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨q ((i + j) % k), ⟨(i + j) % k, Nat.mod_lt _ (by omega), rfl⟩, rfl⟩
    · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨(j + k - i) % k, Nat.mod_lt _ (by omega), ?_⟩
      have e : (i + (j + k - i) % k) % k = j := by
        rw [Nat.add_mod_mod, show i + (j + k - i) = j + k from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      rw [e]
      rfl

/-- A rooted polygon read in the other direction is a rooted polygon; its name is `revName`. -/
theorem exists_rev (hq : Rooted f sec gmax k q) :
    ∃ qR : ℕ → Fin f.n, Rooted f sec gmax k qR ∧
      nameOf qR k = revName (nameOf q k) k ∧
      (Finset.range k).image qR = (Finset.range k).image q ∧ qR 0 = q 0 := by
  obtain ⟨cc, hpoly⟩ := hq.poly
  have h3 := hpoly.three
  have hk0 : 0 < k := by omega
  obtain ⟨cc', hpoly'⟩ := isPolygon_reverse hpoly
  have h0 : q ((k - 0) % k) = q 0 := by rw [Nat.sub_zero, Nat.mod_self]
  refine ⟨fun j => q ((k - j) % k), ⟨⟨cc', hpoly'⟩, hq.le, ?_, ?_⟩,
    (revName_nameOf q hk0).symm, ?_, h0⟩
  · show (q ((k - 0) % k)).val % (mkCtx f sec).m = 0
    rw [h0]
    exact hq.res
  · intro j hj
    show (q ((k - 0) % k)).val / (mkCtx f sec).m ≤ (q ((k - j) % k)).val / (mkCtx f sec).m
    rw [h0]
    exact hq.fib _ (Nat.mod_lt _ hk0)
  · ext z
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(k - j) % k, Nat.mod_lt _ hk0, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(k - j) % k, Nat.mod_lt _ hk0, ?_⟩
      have e : (k - (k - j) % k) % k = j := by
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : k - j < k), show k - (k - j) = j from by omega,
            Nat.mod_eq_of_lt hj]
      rw [e]

/-- **Step 5.**  Every rooted polygon is mapped by a power of the shift onto the qubit set of a
rooted polygon with canonical name (descent on the key). -/
theorem exists_canon (hin : InputOK f sec) (gmax k : ℕ) :
    ∀ (N : ℕ) (q : ℕ → Fin f.n), Rooted f sec gmax k q →
      nameKey (mkCtx f sec) (nameOf q k) = N →
      ∃ σ ∈ shiftG f sec, ∃ q' : ℕ → Fin f.n, Rooted f sec gmax k q' ∧
        isCanon (mkCtx f sec) (nameOf q' k) = true ∧
        (Finset.range k).image q' = ((Finset.range k).image q).map σ.toEmbedding := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hq hN
    by_cases hcan : isCanon (mkCtx f sec) (nameOf q k) = true
    · refine ⟨Equiv.refl _, refl_mem_shiftG f sec, q, hq, hcan, ?_⟩
      ext z
      rw [Finset.mem_map_equiv]
      rfl
    · obtain ⟨i, hi, hcase⟩ := exists_of_not_isCanon _ _ hcan
      rw [length_nameOf] at hi hcase
      have hk0 : 0 < k := by omega
      rcases hcase with ⟨hfi, hlt⟩ | ⟨hfi, hlt⟩
      · rw [getD_nameOf q hi, getD_nameOf q hk0] at hfi
        obtain ⟨σ1, hσ1, q1, hq1, hname, himg1⟩ := exists_rot hin hq hi hfi
        rw [← hname, hN] at hlt
        obtain ⟨σ2, hσ2, q2, hq2, hcan2, himg2⟩ := ih _ hlt q1 hq1 rfl
        refine ⟨σ1.trans σ2, shiftG_trans hσ1 hσ2, q2, hq2, hcan2, ?_⟩
        rw [himg2, himg1]
        ext z
        simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]
      · obtain ⟨qR, hqR, hnameR, himgR, hR0⟩ := exists_rev hq
        rw [← hnameR] at hfi hlt
        rw [getD_nameOf qR hi, getD_nameOf q hk0, ← hR0] at hfi
        obtain ⟨σ1, hσ1, q1, hq1, hname, himg1⟩ := exists_rot hin hqR hi hfi
        rw [← hname, hN] at hlt
        obtain ⟨σ2, hσ2, q2, hq2, hcan2, himg2⟩ := ih _ hlt q1 hq1 rfl
        refine ⟨σ1.trans σ2, shiftG_trans hσ1 hσ2, q2, hq2, hcan2, ?_⟩
        rw [himg2, himg1, himgR]
        ext z
        simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]

end Canon

/-- **Completeness of the root enumeration.**  If every job of the frontier is done for the
property `P` (`JobDone`), then for every chordless polygon of the full Tanner graph with at most
`gmax` qubits some power `σ` of the fibre shift maps its qubit set to the set of a closed path `p`
whose name `p.reverse` is canonical and which has the property `P`. -/
theorem roots_complete (f : CodeFile) (sec : Sec) (hin : InputOK f sec) (gmax D : ℕ)
    (P : List ℕ → Prop)
    (hjobs : ∀ job ∈ frontier (mkCtx f sec) gmax D, JobDone (mkCtx f sec) gmax P job) :
    ∀ (x : Fin f.n ⊕ Fin (checks f sec).length)
      (c : (tanner (rowsC f sec) Finset.univ).Walk x x),
      c.IsCycle → Chordless (rowsC f sec) c → c.length ≤ 2 * gmax →
      ∃ σ ∈ shiftG f sec, ∃ p : List ℕ, isCanon (mkCtx f sec) p.reverse = true ∧ P p ∧ p.Nodup ∧
        (∀ y ∈ p, y < f.n) ∧ (qubitsOf c).map σ.toEmbedding = rowSet f.n p := by
  classical
  intro x c hc hch hlen
  have hm := hin.m_pos
  have h3 := hc.three_le_length
  have hcard := two_mul_card_qubitsOf hc
  have hne : (qubitsOf c).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (qubitsOf c)
    (fun y : Fin f.n => y.val / (mkCtx f sec).m) hne
  obtain ⟨j, hj1, hj2⟩ := exists_shift_iterate_anchor hm a.val
  obtain ⟨σ1, hσ1, hσ1v⟩ := exists_shiftG hin j
  obtain ⟨y, c1, hc1, hlen1, hqu1, hch1⟩ :=
    exists_cycle_of_permutesRows (shiftG_permutesRows hin σ1 hσ1)
      (L := univ) (L' := univ) (fun _ _ => Finset.mem_univ _) hc
  have hch1' := hch1 hch
  have hr : Sum.inl (σ1 a) ∈ c1.support := by
    rw [← mem_qubitsOf, hqu1]
    exact Finset.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨c2, hc2def⟩ : ∃ c2 : (tanner (rowsC f sec) univ).Walk (Sum.inl (σ1 a)) (Sum.inl (σ1 a)),
      c2 = c1.rotate (Sum.inl (σ1 a)) hr := ⟨_, rfl⟩
  have hc2 : c2.IsCycle := by
    rw [hc2def]
    exact hc1.rotate hr
  have hsup : ∀ z, z ∈ c2.support ↔ z ∈ c1.support := by
    intro z
    rw [hc2def]
    exact c1.mem_support_rotate_iff (Sum.inl (σ1 a)) hr
  have hedg : ∀ e, e ∈ c2.edges ↔ e ∈ c1.edges := by
    intro e
    rw [hc2def]
    exact (c1.rotate_edges (Sum.inl (σ1 a)) hr).mem_iff
  have hch2 : Chordless (rowsC f sec) c2 := by
    intro e q q' hneq hq hq' hqe hq'e
    rw [hsup] at hq hq'
    rw [hedg, hedg]
    exact hch1' e q q' hneq hq hq' hqe hq'e
  have hlen2 : c2.length = c1.length := by
    rw [hc2def]
    exact c1.length_rotate _ _
  have hqu2 : qubitsOf c2 = qubitsOf c1 := by
    ext z
    rw [mem_qubitsOf, mem_qubitsOf, hsup]
  obtain ⟨k, q, cc, hpoly, hq0, hk2, himg⟩ :=
    exists_isPolygon_of_chordless_cycle hin.squareFree hc2 hch2
  have hk : k ≤ gmax := by omega
  have hrooted : Rooted f sec gmax k q := by
    refine ⟨⟨cc, hpoly⟩, hk, ?_, ?_⟩
    · rw [hq0, hσ1v, hj1, Nat.mul_mod_left]
    · intro i hi
      have h1 : q i ∈ (Finset.range k).image q :=
        Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
      rw [himg, hqu2, hqu1] at h1
      obtain ⟨b, hb, hbq⟩ := Finset.mem_map.1 h1
      rw [hq0, ← hbq]
      show (σ1 a).val / (mkCtx f sec).m ≤ (σ1 b).val / (mkCtx f sec).m
      rw [hσ1v, hσ1v, hj2, hj2]
      exact hamin b hb
  obtain ⟨σ2, hσ2, q', hq', hcan, himg'⟩ := exists_canon hin gmax k _ q hrooted rfl
  obtain ⟨cc', hpoly'⟩ := hq'.poly
  have hP := P_of_rooted hin D P hjobs hpoly' hq'.le hq'.res hq'.fib
  refine ⟨σ1.trans σ2, shiftG_trans hσ1 hσ2, pth q' k, ?_, hP, ?_, ?_, ?_⟩
  · rw [pth_reverse]
    exact hcan
  · rw [← List.nodup_reverse, pth_reverse]
    unfold nameOf
    apply List.Nodup.map_on _ List.nodup_range
    intro s hs t ht hst
    exact hpoly'.inj s (List.mem_range.1 hs) t (List.mem_range.1 ht) (Fin.ext hst)
  · intro y hy
    obtain ⟨t, _, rfl⟩ := mem_pth.1 hy
    exact (q' t).isLt
  · have h4 : (qubitsOf c).map (σ1.trans σ2).toEmbedding
        = ((Finset.range k).image q).map σ2.toEmbedding := by
      rw [himg, hqu2, hqu1]
      ext z
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]
    rw [h4, ← himg']
    ext z
    rw [mem_rowSet, mem_pth, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, Finset.mem_range.1 ht, rfl⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨t, Finset.mem_range.2 ht, (Fin.ext h).symm⟩

end QEDVerify.Check07.G

#print axioms QEDVerify.Check07.G.roots_complete
