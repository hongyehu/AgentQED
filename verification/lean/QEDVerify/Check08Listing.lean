/-
Verified checker for the "slices with a shared budget" search: the listing of the words of one
slice is complete.

`listing_compl`: `listing t K emit tick left sig w ban a` passes to `emit`, up to the order of
the entries, the list `T ++ w` for EVERY set `T` of at most `left` unbanned local qubits whose
syndrome equals the residual `sig` on the known cells `K`.  "Passes to `emit`" is expressed with
a predicate `Wt L a` on the threaded value `a` that `emit L` establishes and that every later
step preserves.

The stop rule is justified by `cellLB_le`: a sum of `n` columns of weight `≤ cw` has at most
`cw · n` set bits (`popc` never over-counts, `popc_le_card`).
-/
import QEDVerify.Check08Bridge

namespace QEDVerify.Check08

open QEDVerify

/-! ### Arrays -/

theorem getD_set_ne {α : Type} (xs : Array α) (q i : ℕ) (a d : α) (h : q ≠ i) :
    (xs.setIfInBounds q a).getD i d = xs.getD i d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

theorem getD_ofFn {n : ℕ} (g : Fin n → ℕ) {e : ℕ} (he : e < n) :
    (Array.ofFn g).getD e 0 = g ⟨e, he⟩ := by
  simp [Array.getD_eq_getD_getElem?, he]

theorem getD_replicate_false (n i : ℕ) : (Array.replicate n false).getD i false = false := by
  by_cases hi : i < n <;> simp [Array.getD_eq_getD_getElem?, hi]

theorem Ban.mem_ins {b : Ban} {q i : ℕ} (h : (b.ins q).mem i = true) :
    i = q ∨ b.mem i = true := by
  by_cases hiq : i = q
  · exact Or.inl hiq
  · right
    have h' : (decide (i < b.thr) || (b.arr.setIfInBounds q true).getD i false) = true := h
    rw [getD_set_ne _ _ _ _ _ (fun e => hiq e.symm)] at h'
    exact h'

theorem xorSig_getD (E : ℕ) (sig cl : Array ℕ) {e : ℕ} (he : e < E) :
    (xorSig E sig cl).getD e 0 = sig.getD e 0 ^^^ cl.getD e 0 := by
  unfold xorSig
  rw [getD_ofFn _ he]

theorem sigOf_getD (t : SliceTab) (L : List ℕ) {e : ℕ} (he : e < t.E) :
    (sigOf t L).getD e 0 = sigCell t L e := by
  unfold sigOf
  rw [getD_ofFn _ he]
  rfl

theorem targetArr_getD (c : Ctx) (s : State) (u : ℕ) {e : ℕ} (he : e < (c.tab u).E) :
    (targetArr c s u).getD e 0 =
      if isUnf s.unf ((c.tab u).neiAt e) then 0 else tgtAt c s.syn u e := by
  unfold targetArr
  rw [getD_ofFn _ he]

/-! ### Sums of columns -/

theorem xor_cancel2 (a s : ℕ) : (a ^^^ s) ^^^ a = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases s.testBit i <;> rfl

theorem xor_cancel3 (a b s : ℕ) : ((a ^^^ (b ^^^ s)) ^^^ a) ^^^ b = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases s.testBit i <;> rfl

theorem foldl_xor_acc (g : ℕ → ℕ) :
    ∀ (L : List ℕ) (a : ℕ),
      L.foldl (fun a l => a ^^^ g l) a = a ^^^ L.foldl (fun a l => a ^^^ g l) 0 := by
  intro L
  induction L with
  | nil =>
    intro a
    simp
  | cons x r ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons, ih (a ^^^ g x), ih (0 ^^^ g x), Nat.zero_xor,
      Nat.xor_assoc]

theorem sigCell_nil (t : SliceTab) (e : ℕ) : sigCell t [] e = 0 := rfl

theorem sigCell_cons (t : SliceTab) (q : ℕ) (L : List ℕ) (e : ℕ) :
    sigCell t (q :: L) e = t.c q e ^^^ sigCell t L e := by
  unfold sigCell
  rw [List.foldl_cons, foldl_xor_acc (fun l => t.c l e), Nat.zero_xor]

theorem sigCell_perm (t : SliceTab) (e : ℕ) {L L' : List ℕ} (h : L.Perm L') :
    sigCell t L e = sigCell t L' e := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [sigCell_cons, sigCell_cons, ih]
  | swap x y l =>
    rw [sigCell_cons, sigCell_cons, sigCell_cons, sigCell_cons, ← Nat.xor_assoc, ← Nat.xor_assoc,
      Nat.xor_comm (t.c y e)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem testBit_sigCell_exists (t : SliceTab) (e b : ℕ) :
    ∀ L : List ℕ, (sigCell t L e).testBit b = true → ∃ l ∈ L, (t.c l e).testBit b = true := by
  intro L
  induction L with
  | nil =>
    intro h
    rw [sigCell_nil, Nat.zero_testBit] at h
    exact absurd h Bool.false_ne_true
  | cons x r ih =>
    intro h
    rw [sigCell_cons, Nat.testBit_xor] at h
    cases hx : (t.c x e).testBit b with
    | true => exact ⟨x, List.mem_cons_self, hx⟩
    | false =>
      rw [hx] at h
      have hr : (sigCell t r e).testBit b = true := by simpa using h
      obtain ⟨l, hl, hb⟩ := ih hr
      exact ⟨l, List.mem_cons_of_mem _ hl, hb⟩

/-! ### Counting bits -/

/-- The set of positions of the set bits of `x`. -/
def bitSet (x : ℕ) : Finset ℕ := (Finset.range (x + 1)).filter fun i => x.testBit i = true

theorem mem_bitSet {x i : ℕ} : i ∈ bitSet x ↔ x.testBit i = true := by
  unfold bitSet
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 : 2 ^ i ≤ x := Nat.ge_two_pow_of_testBit h
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    exact ⟨by omega, h⟩

theorem bitSet_zero : bitSet 0 = ∅ := by
  ext i
  rw [mem_bitSet, Nat.zero_testBit]
  simp

theorem testBit_clear_self {x k : ℕ} (h : x.testBit k = true) :
    (x ^^^ (1 <<< k)).testBit k = false := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, h]
  simp

theorem testBit_clear_ne {x k i : ℕ} (h : k ≠ i) :
    (x ^^^ (1 <<< k)).testBit i = x.testBit i := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [h]

theorem bitSet_clear {x : ℕ} (hx : x ≠ 0) :
    x.log2 ∉ bitSet (x ^^^ (1 <<< x.log2)) ∧
      bitSet x = insert x.log2 (bitSet (x ^^^ (1 <<< x.log2))) := by
  have hk : x.testBit x.log2 = true := Nat.testBit_log2 hx
  constructor
  · rw [mem_bitSet, testBit_clear_self hk]
    exact Bool.false_ne_true
  · ext i
    rw [Finset.mem_insert, mem_bitSet, mem_bitSet]
    by_cases hi : i = x.log2
    · rw [hi]
      exact ⟨fun _ => Or.inl rfl, fun _ => hk⟩
    · rw [testBit_clear_ne (fun h => hi h.symm)]
      exact ⟨Or.inr, fun h => h.resolve_left hi⟩

theorem popc_succ_ne {f x : ℕ} (hx : x ≠ 0) :
    popc (f + 1) x = popc f (x ^^^ (1 <<< x.log2)) + 1 := by
  simp only [popc, hx, ↓reduceIte]

theorem popc_succ_zero (f : ℕ) : popc (f + 1) 0 = 0 := by
  simp only [popc, ↓reduceIte]

/-- `popc` never over-counts. -/
theorem popc_le_card : ∀ f x : ℕ, popc f x ≤ (bitSet x).card := by
  intro f
  induction f with
  | zero =>
    intro x
    exact Nat.zero_le _
  | succ f ih =>
    intro x
    by_cases hx : x = 0
    · rw [hx, popc_succ_zero]
      exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := bitSet_clear hx
      rw [popc_succ_ne hx, h2, Finset.card_insert_of_notMem h1]
      exact Nat.succ_le_succ (ih _)

/-- `popc` is exact when it did not run out of fuel. -/
theorem popc_eq_card : ∀ f x : ℕ, popc f x < f → popc f x = (bitSet x).card := by
  intro f
  induction f with
  | zero =>
    intro x h
    exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro x h
    by_cases hx : x = 0
    · rw [hx, popc_succ_zero, bitSet_zero, Finset.card_empty]
    · obtain ⟨h1, h2⟩ := bitSet_clear hx
      rw [popc_succ_ne hx] at h ⊢
      rw [h2, Finset.card_insert_of_notMem h1, ih _ (by omega)]

theorem card_bitSet_xor_le (a b : ℕ) :
    (bitSet (a ^^^ b)).card ≤ (bitSet a).card + (bitSet b).card := by
  have hsub : bitSet (a ^^^ b) ⊆ bitSet a ∪ bitSet b := by
    intro i hi
    rw [mem_bitSet, Nat.testBit_xor] at hi
    rw [Finset.mem_union, mem_bitSet, mem_bitSet]
    cases ha : a.testBit i with
    | true => exact Or.inl rfl
    | false =>
      rw [ha] at hi
      right
      simpa using hi
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

theorem card_bitSet_sigCell_le (t : SliceTab) (e cw : ℕ) :
    ∀ L : List ℕ, (∀ l ∈ L, (bitSet (t.c l e)).card ≤ cw) →
      (bitSet (sigCell t L e)).card ≤ cw * L.length := by
  intro L
  induction L with
  | nil =>
    intro _
    rw [sigCell_nil, bitSet_zero, Finset.card_empty]
    exact Nat.zero_le _
  | cons x r ih =>
    intro h
    have h1 := card_bitSet_xor_le (t.c x e) (sigCell t r e)
    have h2 := h x List.mem_cons_self
    have h3 := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rw [sigCell_cons, List.length_cons, Nat.mul_succ]
    omega

theorem cellLB_le {cw x n : ℕ} (h : (bitSet x).card ≤ cw * n) : cellLB cw x ≤ n := by
  unfold cellLB
  rcases Nat.eq_zero_or_pos cw with h0 | hpos
  · rw [h0, Nat.div_zero]
    exact Nat.zero_le _
  · have h1 := popc_le_card 64 x
    have h3 : (n + 1) * cw = cw * n + cw := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have h2 : (popc 64 x + cw - 1) / cw < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul hpos, h3]
      omega
    omega

/-! ### Facts about the tables, from `checkCtx` -/

theorem cols_all {c : Ctx} (h : chkCols c = true) {v e l : ℕ} (hv : v < c.NS)
    (he : e < (c.tab v).E) (hl : l < (c.tab v).nQ) :
    (bitSet ((c.tab v).c l e)).card ≤ (c.tab v).cwAt e ∧
      ((c.tab v).nzAt e = true → (c.tab v).c l e ≠ 0) ∧
      ∀ b, ((c.tab v).c l e).testBit b = true → l ∈ (c.tab v).incAt e b := by
  unfold chkCols at h
  have h0 := Bridge.allR_iff.1 h v hv
  have h1 := Bridge.allR_iff.1 h0 e he
  have h2 := Bridge.allR_iff.1 h1 l hl
  obtain ⟨h3, hE⟩ := Bridge.and_true' h2
  obtain ⟨h4, hD⟩ := Bridge.and_true' h3
  obtain ⟨h5, hC⟩ := Bridge.and_true' h4
  obtain ⟨hA, hB⟩ := Bridge.and_true' h5
  have hB' : popc 64 ((c.tab v).c l e) ≤ (c.tab v).cwAt e := of_decide_eq_true hB
  have hC' : (c.tab v).cwAt e < 64 := of_decide_eq_true hC
  refine ⟨?_, ?_, ?_⟩
  · rw [← popc_eq_card 64 _ (by omega)]
    exact hB'
  · intro hnz
    exact bne_iff_ne.1 (Bridge.not_or hD hnz)
  · intro b hb
    have hlt : b < ((c.tab v).rowsAt e).size := by
      by_contra hcon
      have h6 := Bridge.testBit_of_shiftRight_zero (beq_iff_eq.1 hA) (Nat.le_of_not_lt hcon)
      rw [hb] at h6
      exact Bool.noConfusion h6
    exact List.contains_iff_mem.1 (Bridge.not_or (Bridge.allR_iff.1 hE b hlt) hb)

theorem misc_facts {c : Ctx} (h : chkMisc c = true) {v : ℕ} (hv : v < c.NS) :
    (c.tab v).allq = List.range (c.tab v).nQ ∧ ∀ i, (c.tab v).ban0.getD i false = false := by
  unfold chkMisc at h
  have h0 := Bridge.allR_iff.1 h v hv
  obtain ⟨h1, h2⟩ := Bridge.and_true' h0
  refine ⟨beq_iff_eq.1 h1, fun i => ?_⟩
  rw [beq_iff_eq.1 h2]
  exact getD_replicate_false _ _

/-! ### The stop rule and the choice of a row -/

theorem stopRule_false (t : SliceTab) (K : List ℕ) (hK : ∀ e ∈ K, e < t.E)
    (hcw : ∀ e, e < t.E → ∀ l, l < t.nQ → (bitSet (t.c l e)).card ≤ t.cwAt e)
    (sig : Array ℕ) (left : ℕ) (T : List ℕ) (hT : ∀ l ∈ T, l < t.nQ) (hlen : T.length ≤ left)
    (hcl : ∀ e ∈ K, sig.getD e 0 = sigCell t T e) : stopRule t K sig left = false := by
  cases h : stopRule t K sig left with
  | false => rfl
  | true =>
    exfalso
    unfold stopRule at h
    obtain ⟨e, he, hlt⟩ := List.any_eq_true.1 h
    have hlt' : left < cellLB (t.cwAt e) (sig.getD e 0) := of_decide_eq_true hlt
    rw [hcl e he] at hlt'
    have h1 := cellLB_le (card_bitSet_sigCell_le t e (t.cwAt e) T
      (fun l hl => hcw e (hK e he) l (hT l hl)))
    omega

theorem pickBit_spec {x : ℕ} (hx : x ≠ 0) : x.testBit (pickBit x) = true := by
  have h : pickBit x = if x.testBit (lowBit x) = true then lowBit x else x.log2 := rfl
  rw [h]
  split
  · assumption
  · exact Nat.testBit_log2 hx

/-! ### The candidate loop -/

theorem branch_pers {α : Type} (R : α → Prop) (f : ℕ → Ban → α → α)
    (hf : ∀ q b a, R a → R (f q b a)) :
    ∀ (cands : List ℕ) (ban : Ban) (a : α), R a → R (branch f cands ban a) := by
  intro cands
  induction cands with
  | nil =>
    intro ban a ha
    simp only [branch]
    exact ha
  | cons q qs ih =>
    intro ban a ha
    simp only [branch]
    split
    · exact ih ban a ha
    · exact ih _ _ (hf _ _ _ ha)

/-- If some candidate belongs to the solution `T` (which avoids the banned qubits), the loop
calls `f q ban'` for an element `q` of `T` with a set `ban'` that avoids the rest of `T`. -/
theorem branch_compl {α : Type} (Wt : α → Prop) (f : ℕ → Ban → α → α) (T : List ℕ)
    (hpers : ∀ q b a, Wt a → Wt (f q b a))
    (hest : ∀ q b a, q ∈ T → (∀ i ∈ T, i ≠ q → b.mem i = false) → Wt (f q b a)) :
    ∀ (cands : List ℕ) (ban : Ban) (a : α), (∀ i ∈ T, ban.mem i = false) →
      (∃ q ∈ cands, q ∈ T) → Wt (branch f cands ban a) := by
  intro cands
  induction cands with
  | nil =>
    intro ban a _ hex
    obtain ⟨q, hq, -⟩ := hex
    exact absurd hq List.not_mem_nil
  | cons q qs ih =>
    intro ban a hav hex
    simp only [branch]
    split
    · rename_i hm
      apply ih ban a hav
      obtain ⟨q', hq', hT⟩ := hex
      rcases List.mem_cons.1 hq' with h | h
      · exfalso
        rw [h] at hT
        have h1 := hav q hT
        rw [hm] at h1
        exact Bool.noConfusion h1
      · exact ⟨q', h, hT⟩
    · by_cases hqT : q ∈ T
      · apply branch_pers Wt f hpers
        apply hest q _ a hqT
        intro i hi hiq
        cases hmi : (ban.ins q).mem i with
        | false => rfl
        | true =>
          rcases Ban.mem_ins hmi with h | h
          · exact absurd h hiq
          · rw [hav i hi] at h
            exact Bool.noConfusion h
      · apply ih
        · intro i hi
          cases hmi : (ban.ins q).mem i with
          | false => rfl
          | true =>
            rcases Ban.mem_ins hmi with h | h
            · rw [h] at hi
              exact absurd hi hqT
            · rw [hav i hi] at h
              exact Bool.noConfusion h
        · obtain ⟨q', hq', hT⟩ := hex
          rcases List.mem_cons.1 hq' with h | h
          · rw [h] at hT
            exact absurd hT hqT
          · exact ⟨q', h, hT⟩

/-! ### The listing -/

/-- A property of the threaded value that `emit` and `tick` preserve is preserved by the
listing. -/
theorem listing_pers {α : Type} (t : SliceTab) (K : List ℕ) (emit : List ℕ → α → α)
    (tick : α → α) (R : α → Prop) (hemit : ∀ L a, R a → R (emit L a))
    (htick : ∀ a, R a → R (tick a)) :
    ∀ (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban) (a : α),
      R a → R (listing t K emit tick left sig w ban a) := by
  intro left
  induction left with
  | zero =>
    intro sig w ban a ha
    simp only [listing]
    split
    · exact htick a ha
    · exact hemit w _ (htick a ha)
  | succ left ih =>
    intro sig w ban a ha
    simp only [listing]
    split
    · exact htick a ha
    · split
      · exact branch_pers R _ (fun q b a' ha' => ih _ _ _ _ ha') _ _ _ (htick a ha)
      · exact branch_pers R _ (fun q b a' ha' => ih _ _ _ _ ha') _ _ _ (hemit w _ (htick a ha))

/-- **Completeness of the listing (C8-R10, C9-R10 for this checker).**  Let `T` be a set of at
most `left` unbanned local qubits whose syndrome equals the residual `sig` on the known cells.
Then the listing passes `T ++ w` to `emit`, up to the order of the entries: any predicate `Wt`
that is invariant under permutations of the list, established by `emit` and preserved by later
calls of `emit` and `tick` holds for `T ++ w` afterwards. -/
theorem listing_compl {α : Type} (t : SliceTab) (K : List ℕ) (emit : List ℕ → α → α)
    (tick : α → α) (hK : ∀ e ∈ K, e < t.E)
    (hcw : ∀ e, e < t.E → ∀ l, l < t.nQ → (bitSet (t.c l e)).card ≤ t.cwAt e)
    (hinc : ∀ e, e < t.E → ∀ l, l < t.nQ → ∀ b, (t.c l e).testBit b = true → l ∈ t.incAt e b)
    (hall : t.allq = List.range t.nQ)
    (Wt : List ℕ → α → Prop)
    (hperm : ∀ L L' a, L.Perm L' → Wt L a → Wt L' a)
    (hest : ∀ L a, Wt L (emit L a))
    (hpe : ∀ L L' a, Wt L a → Wt L (emit L' a))
    (hpt : ∀ L a, Wt L a → Wt L (tick a)) :
    ∀ (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban) (a : α) (T : List ℕ),
      T.Nodup → (∀ l ∈ T, l < t.nQ) → (∀ l ∈ T, ban.mem l = false) → T.length ≤ left →
      (∀ e ∈ K, sig.getD e 0 = sigCell t T e) →
      Wt (T ++ w) (listing t K emit tick left sig w ban a) := by
  intro left
  induction left with
  | zero =>
    intro sig w ban a T _ hT _ hlen hcl
    have hstop := stopRule_false t K hK hcw sig 0 T hT hlen hcl
    have hT0 : T = [] := by
      cases T with
      | nil => rfl
      | cons x r =>
        rw [List.length_cons] at hlen
        omega
    subst hT0
    simp only [listing, hstop, Bool.false_eq_true, ↓reduceIte]
    exact hest w _
  | succ left ih =>
    intro sig w ban a T hnd hT hban hlen hcl
    have hstop := stopRule_false t K hK hcw sig (left + 1) T hT hlen hcl
    have hestB : ∀ q b a', q ∈ T → (∀ i ∈ T, i ≠ q → b.mem i = false) →
        Wt (T ++ w) (listing t K emit tick left (xorSig t.E sig (t.col.getD q #[])) (q :: w)
          b a') := by
      intro q b a' hq hb
      have hperm1 : (T.erase q ++ q :: w).Perm (T ++ w) := by
        have h1 : (T.erase q ++ q :: w).Perm (q :: (T.erase q ++ w)) := List.perm_middle
        have h2 : (q :: T.erase q).Perm T := (List.perm_cons_erase hq).symm
        exact h1.trans (h2.append_right w)
      apply hperm _ _ _ hperm1
      apply ih
      · exact hnd.erase q
      · intro l hl
        exact hT l ((List.Nodup.mem_erase_iff hnd).1 hl).2
      · intro l hl
        obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff hnd).1 hl
        exact hb l hmem hne
      · have h3 := List.length_erase_of_mem hq
        omega
      · intro e he
        rw [xorSig_getD _ _ _ (hK e he), hcl e he, sigCell_perm t e (List.perm_cons_erase hq),
          sigCell_cons]
        exact xor_cancel2 _ _
    have hpersB : ∀ q b a', Wt (T ++ w) a' →
        Wt (T ++ w) (listing t K emit tick left (xorSig t.E sig (t.col.getD q #[])) (q :: w)
          b a') := by
      intro q b a' ha'
      exact listing_pers t K emit tick (Wt (T ++ w)) (fun L a h => hpe _ L a h)
        (fun a h => hpt _ a h) _ _ _ _ _ ha'
    simp only [listing, hstop, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i e hfo
      have he : e ∈ K := List.mem_of_find?_eq_some hfo
      have hne : sig.getD e 0 ≠ 0 := by
        have h1 : (sig.getD e 0 != 0) = true :=
          List.find?_some (p := fun e => sig.getD e 0 != 0) (l := K) hfo
        exact bne_iff_ne.1 h1
      have hbit := pickBit_spec hne
      obtain ⟨l, hl, hlb⟩ : ∃ l ∈ T, (t.c l e).testBit (pickBit (sig.getD e 0)) = true := by
        apply testBit_sigCell_exists
        rw [← hcl e he]
        exact hbit
      refine branch_compl (Wt (T ++ w))
        (fun q ban' a' =>
          listing t K emit tick left (xorSig t.E sig (t.col.getD q #[])) (q :: w) ban' a')
        T hpersB hestB _ _ _ hban ⟨l, ?_, hl⟩
      exact hinc e (hK e he) l (hT l hl) _ hlb
    · by_cases hT0 : T = []
      · subst hT0
        exact branch_pers (Wt ([] ++ w)) _ hpersB _ _ _ (hest w _)
      · obtain ⟨q, hq⟩ : ∃ q, q ∈ T := by
          cases T with
          | nil => exact absurd rfl hT0
          | cons x r => exact ⟨x, List.mem_cons_self⟩
        refine branch_compl (Wt (T ++ w))
          (fun q ban' a' =>
            listing t K emit tick left (xorSig t.E sig (t.col.getD q #[])) (q :: w) ban' a')
          T hpersB hestB _ _ _ hban ⟨q, ?_, hq⟩
        rw [hall]
        exact List.mem_range.2 (hT q hq)

end QEDVerify.Check08
