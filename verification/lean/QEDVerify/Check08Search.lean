/-
Verified checker for the "slices with a shared budget" search: the search is complete.

`search_complete`: let `X` be a family of slice words with the properties `Target c W X`
(zero syndrome cell by cell, total weight `≤ W`, an admissible active set, root slice in normal
position).  If every job of `jobsOf c W` ends with `bad = 0`, then the union of the words of `X`
passed the test `inSpan`.

The proof follows the path of `X` through the search. At every state the slice whose event
`(|X v| + prio v, v)` is least is the one that is followed (`exists_least`); the floors written
for the other slices are valid for `X` (`evFloor_le_of_least`, C8-R18 (b); `slFloor_le`,
C8-R13 / C9-R13); the weight of the followed slice is at most the cap (`le_capFor`); the listing
emits the word of `X` (`listing_compl`); `accept` lets it pass and the next state agrees with
`X` again (`agrees_next`).  The invariant is `Agrees`.
-/
import QEDVerify.Check08Listing

namespace QEDVerify.Check08

open QEDVerify

/-! ### The facts about the tables that the search uses -/

structure Tabs (c : Ctx) : Prop where
  pair : chkPair c = true
  cols : chkCols c = true
  misc : chkMisc c = true

theorem Tabs.of_check {f : CodeFile} {sec : Sec} {c : Ctx} (hc : checkCtx f sec c = true) :
    Tabs c := by
  unfold checkCtx at hc
  obtain ⟨h8, -⟩ := Bridge.and_true' hc
  obtain ⟨h7, -⟩ := Bridge.and_true' h8
  obtain ⟨h6, hmisc⟩ := Bridge.and_true' h7
  obtain ⟨h5, hcols⟩ := Bridge.and_true' h6
  obtain ⟨h4, -⟩ := Bridge.and_true' h5
  obtain ⟨h3, -⟩ := Bridge.and_true' h4
  obtain ⟨-, hpair⟩ := Bridge.and_true' h3
  exact ⟨hpair, hcols, hmisc⟩

/-! ### Sums over the unfixed slices -/

/-- The weight of `X` on the slices of a list of entries. -/
def sumW (X : ℕ → List ℕ) : List UEnt → ℕ
  | [] => 0
  | e :: r => (X e.id).length + sumW X r

/-- The same, without the entries of slice `v`. -/
def sumOthers (X : ℕ → List ℕ) (v : ℕ) : List UEnt → ℕ
  | [] => 0
  | e :: r => (if e.id = v then 0 else (X e.id).length) + sumOthers X v r

theorem sumOthers_le_sumW (X : ℕ → List ℕ) (v : ℕ) :
    ∀ unf : List UEnt, sumOthers X v unf ≤ sumW X unf := by
  intro unf
  induction unf with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    simp only [sumOthers, sumW]
    split <;> omega

theorem sumOthers_add_le (X : ℕ → List ℕ) (ev : UEnt) :
    ∀ unf : List UEnt, ev ∈ unf → (X ev.id).length + sumOthers X ev.id unf ≤ sumW X unf := by
  intro unf
  induction unf with
  | nil =>
    intro h
    exact absurd h List.not_mem_nil
  | cons a r ih =>
    intro h
    simp only [sumOthers, sumW]
    by_cases ha : a.id = ev.id
    · rw [ite_eq_left ha, ha]
      have h1 := sumOthers_le_sumW X ev.id r
      omega
    · rw [ite_eq_right ha]
      rcases List.mem_cons.1 h with h1 | h1
      · exact absurd (congrArg UEnt.id h1).symm ha
      · have h2 := ih h1
        omega

theorem sumLo_le_sumW (X : ℕ → List ℕ) :
    ∀ unf : List UEnt, (∀ eu ∈ unf, eu.lo ≤ (X eu.id).length) → sumLo unf ≤ sumW X unf := by
  intro unf
  induction unf with
  | nil =>
    intro _
    exact Nat.le_refl _
  | cons a r ih =>
    intro h
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun eu heu => h eu (List.mem_cons_of_mem _ heu))
    simp only [sumLo, sumW]
    omega

theorem sumW_filter_map (X : ℕ → List ℕ) (v : ℕ) (g : UEnt → UEnt)
    (hg : ∀ eu, (g eu).id = eu.id) :
    ∀ unf : List UEnt, sumW X ((unf.filter fun eu => eu.id != v).map g) = sumOthers X v unf := by
  intro unf
  induction unf with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : a.id = v
    · rw [List.filter_cons_of_neg (by simp [ha]), ih]
      simp only [sumOthers, ha, ↓reduceIte]
      omega
    · rw [List.filter_cons_of_pos (by simp [ha]), List.map_cons]
      simp only [sumW, sumOthers, ha, ↓reduceIte, hg]
      rw [ih]

theorem sumW_map (X : ℕ → List ℕ) (g : ℕ → UEnt) (hg : ∀ v, (g v).id = v) :
    ∀ A : List ℕ, sumW X (A.map g) = (A.map fun v => (X v).length).sum := by
  intro A
  induction A with
  | nil => rfl
  | cons a r ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [sumW, hg]

theorem sum_filter_le (h : ℕ → ℕ) (p : ℕ → Bool) :
    ∀ l : List ℕ, ((l.filter p).map h).sum ≤ (l.map h).sum := by
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_neg hp, List.map_cons, List.sum_cons]
      omega

/-! ### Unfixed slices, known cells -/

theorem isUnf_true {unf : List UEnt} {u : ℕ} : isUnf unf u = true ↔ ∃ e ∈ unf, e.id = u := by
  unfold isUnf
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, beq_iff_eq.1 h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, beq_iff_eq.2 h⟩

theorem isUnf_false {unf : List UEnt} {u : ℕ} : isUnf unf u = false ↔ ∀ e ∈ unf, e.id ≠ u := by
  rw [← Bool.not_eq_true, isUnf_true]
  constructor
  · intro h e he heq
    exact h ⟨e, he, heq⟩
  · rintro h ⟨e, he, heq⟩
    exact h e he heq

theorem mem_knownCells {c : Ctx} {unf : List UEnt} {u e : ℕ} :
    e ∈ knownCells c unf u ↔ e < (c.tab u).E ∧ isUnf unf ((c.tab u).neiAt e) = false := by
  unfold knownCells
  rw [List.mem_filter, List.mem_range, Bool.not_eq_true']

/-- On a known cell the target stored for a slice is the syndrome of its own word. -/
theorem tgt_known {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X)
    {unf : List UEnt} {syn : List (ℕ × Array ℕ)}
    (hsyn : ∀ v, v < c.NS → isUnf unf v = false → ∀ e, e < (c.tab v).E →
      (lookupSyn syn v).getD e 0 = sigCell (c.tab v) (X v) e)
    {u e : ℕ} (hu : u < c.NS) (he : e ∈ knownCells c unf u) :
    tgtAt c syn u e = sigCell (c.tab u) (X u) e := by
  obtain ⟨heE, hfix⟩ := mem_knownCells.1 he
  obtain ⟨hn, hr, -, -, -⟩ := Bridge.pair_facts ht.pair hu heE
  unfold tgtAt
  rw [hsyn _ hn hfix _ hr]
  exact (hX.cells u hu e heE).symm

/-! ### Floors -/

/-- C8-R13 / C9-R13 for this checker: the floor from one cell is valid for every non-empty word
with that syndrome. -/
theorem cellFloor_le {c : Ctx} (ht : Tabs c) {v e : ℕ} (hv : v < c.NS) (he : e < (c.tab v).E)
    (T : List ℕ) (hT : ∀ l ∈ T, l < (c.tab v).nQ) (hne : 1 ≤ T.length) :
    cellFloor (c.tab v) e (sigCell (c.tab v) T e) ≤ T.length := by
  unfold cellFloor
  split
  · rename_i h0
    split
    · rename_i hnz
      rcases T with _ | ⟨q, _ | ⟨q', r⟩⟩
      · exact absurd hne (Nat.not_succ_le_zero 0)
      · exfalso
        rw [sigCell_cons, sigCell_nil, Nat.xor_zero] at h0
        exact (cols_all ht.cols hv he (hT q List.mem_cons_self)).2.1 hnz h0
      · simp only [List.length_cons]
        omega
    · exact hne
  · exact cellLB_le (card_bitSet_sigCell_le _ e _ T
      (fun l hl => (cols_all ht.cols hv he (hT l hl)).1))

theorem foldl_max_le (g : ℕ → ℕ) (n : ℕ) :
    ∀ (l : List ℕ) (m : ℕ), m ≤ n → (∀ e ∈ l, g e ≤ n) →
      l.foldl (fun m e => max m (g e)) m ≤ n := by
  intro l
  induction l with
  | nil =>
    intro m hm _
    exact hm
  | cons x r ih =>
    intro m hm h
    rw [List.foldl_cons]
    exact ih _ (max_le hm (h x List.mem_cons_self)) (fun e he => h e (List.mem_cons_of_mem _ he))

theorem slFloor_le {c : Ctx} (ht : Tabs c) {X : ℕ → List ℕ} {unf : List UEnt}
    {syn : List (ℕ × Array ℕ)} {u : ℕ} (hu : u < c.NS) (hlt : ∀ l ∈ X u, l < (c.tab u).nQ)
    (hne : 1 ≤ (X u).length)
    (htg : ∀ e ∈ knownCells c unf u, tgtAt c syn u e = sigCell (c.tab u) (X u) e) :
    slFloor c unf syn u ≤ (X u).length := by
  unfold slFloor
  apply foldl_max_le (fun e => cellFloor (c.tab u) e (tgtAt c syn u e)) _ _ _ hne
  intro e he
  show cellFloor (c.tab u) e (tgtAt c syn u e) ≤ (X u).length
  rw [htg e he]
  exact cellFloor_le ht hu (mem_knownCells.1 he).1 _ hlt hne

/-! ### The least event (C8-R18 for this checker) -/

theorem exists_least (wtf : ℕ → ℕ) :
    ∀ unf : List UEnt, unf ≠ [] → ∃ ev, LeastAt unf wtf ev := by
  intro unf
  induction unf with
  | nil =>
    intro h
    exact absurd rfl h
  | cons a r ih =>
    intro _
    by_cases hr : r = []
    · subst hr
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro eu heu
      rw [List.mem_singleton] at heu
      rw [heu]
    · obtain ⟨ev, hev, hmin⟩ := ih hr
      rcases le_total (ekey a (wtf a.id)) (ekey ev (wtf ev.id)) with h | h
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro eu heu
        rcases List.mem_cons.1 heu with h1 | h1
        · rw [h1]
        · exact le_trans h (hmin eu h1)
      · refine ⟨ev, List.mem_cons_of_mem _ hev, ?_⟩
        intro eu heu
        rcases List.mem_cons.1 heu with h1 | h1
        · rw [h1]
          exact h
        · exact hmin eu h1

/-- If the event of `ev` is least, every other slice has at least the weight `evFloor`. -/
theorem evFloor_le_of_least {unf : List UEnt} {wtf : ℕ → ℕ} {ev eu : UEnt}
    (h : LeastAt unf wtf ev) (heu : eu ∈ unf) (_hne : eu.id ≠ ev.id) :
    evFloor (wtf ev.id) ev.prio eu.prio eu.id ev.id ≤ wtf eu.id := by
  have h1 := h.2 eu heu
  unfold ekey at h1
  rw [Prod.Lex.toLex_le_toLex] at h1
  dsimp only at h1
  unfold evFloor
  rw [Int.toNat_le]
  rcases h1 with h1 | ⟨h1, h2⟩
  · split_ifs <;> omega
  · have h3 : ¬ eu.id < ev.id := by omega
    rw [ite_eq_right h3]
    omega

theorem evFloor_mono {k k' : ℕ} (h : k ≤ k') (pv pu : ℤ) (u v : ℕ) :
    evFloor k pv pu u v ≤ evFloor k' pv pu u v := by
  unfold evFloor
  split_ifs <;> omega

/-! ### The cap -/

theorem needOthers_mono (ev : UEnt) {k k' : ℕ} (h : k ≤ k') :
    ∀ unf : List UEnt, needOthers ev k unf ≤ needOthers ev k' unf := by
  intro unf
  induction unf with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    simp only [needOthers]
    have h1 := evFloor_mono h ev.prio a.prio a.id ev.id
    by_cases ha : a.id = ev.id
    · rw [ite_eq_left ha, ite_eq_left ha]
      omega
    · rw [ite_eq_right ha, ite_eq_right ha]
      omega

theorem needOthers_le (X : ℕ → List ℕ) (ev : UEnt) (k : ℕ) :
    ∀ unf : List UEnt,
      (∀ eu ∈ unf, eu.id ≠ ev.id →
        max eu.lo (evFloor k ev.prio eu.prio eu.id ev.id) ≤ (X eu.id).length) →
      needOthers ev k unf ≤ sumOthers X ev.id unf := by
  intro unf
  induction unf with
  | nil =>
    intro _
    exact Nat.le_refl _
  | cons a r ih =>
    intro h
    have h2 := ih (fun eu heu => h eu (List.mem_cons_of_mem _ heu))
    simp only [needOthers, sumOthers]
    by_cases ha : a.id = ev.id
    · rw [ite_eq_left ha, ite_eq_left ha]
      omega
    · rw [ite_eq_right ha, ite_eq_right ha]
      have h1 := h a List.mem_cons_self ha
      omega

theorem feas_iff {W : ℕ} {s : State} {ev : UEnt} {k : ℕ} :
    feas W s ev k = true ↔ s.spent + k + needOthers ev k s.unf ≤ W := by
  unfold feas
  exact decide_eq_true_iff

theorem feas_anti {W : ℕ} {s : State} {ev : UEnt} {k k' : ℕ} (h : k ≤ k')
    (hf : feas W s ev k' = true) : feas W s ev k = true := by
  rw [feas_iff] at hf ⊢
  have h1 := needOthers_mono ev h s.unf
  omega

theorem le_capScan (W : ℕ) (s : State) (ev : UEnt) :
    ∀ fuel k : ℕ, k ≤ capScan W s ev fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k
    exact Nat.le_refl k
  | succ fuel ih =>
    intro k
    simp only [capScan]
    split
    · exact le_trans (Nat.le_succ k) (ih (k + 1))
    · exact Nat.le_refl _

theorem capScan_ge {W : ℕ} {s : State} {ev : UEnt} {k' : ℕ} (hf : feas W s ev k' = true) :
    ∀ fuel k : ℕ, k ≤ k' → k' ≤ k + fuel → k' ≤ capScan W s ev fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ h2
    simp only [capScan]
    omega
  | succ fuel ih =>
    intro k h1 h2
    simp only [capScan]
    split
    · by_cases hk : k' = k
      · rw [hk]
        exact le_trans (Nat.le_succ k) (le_capScan W s ev fuel (k + 1))
      · exact ih (k + 1) (by omega) (by omega)
    · rename_i hnf
      by_contra hcon
      exact hnf (feas_anti (by omega) hf)

/-- A weight with which the slice can be next is at most the cap. -/
theorem le_capFor {W : ℕ} {s : State} {ev : UEnt} {k' : ℕ} (hf : feas W s ev k' = true) :
    k' ≤ capFor W s ev := by
  unfold capFor
  apply capScan_ge hf W 0 (Nat.zero_le _)
  rw [feas_iff] at hf
  omega

/-! ### The invariant -/

/-- The state agrees with the family `X` of slice words. -/
structure Agrees (c : Ctx) (W : ℕ) (X : ℕ → List ℕ) (s : State) : Prop where
  /-- the unfixed slices are slices, are not empty in `X`, and their floors are valid -/
  ent : ∀ eu ∈ s.unf, eu.id < c.NS ∧ 1 ≤ (X eu.id).length ∧ eu.lo ≤ (X eu.id).length
  /-- the stored syndromes of the fixed slices are those of `X` -/
  syn : ∀ v, v < c.NS → isUnf s.unf v = false → ∀ e, e < (c.tab v).E →
    (lookupSyn s.syn v).getD e 0 = sigCell (c.tab v) (X v) e
  /-- the weight spent plus the weight of `X` on the unfixed slices is within the budget -/
  budget : s.spent + sumW X s.unf ≤ W
  /-- the qubits of `X` are those collected so far and those of the unfixed slices -/
  acc : ∀ g, (fullMask c X).testBit g = true ↔
    (s.acc.testBit g = true ∨ ∃ eu ∈ s.unf, ∃ l ∈ X eu.id, (c.tab eu.id).q l = g)

/-- The state that `accept` passes on. -/
def nextState (c : Ctx) (s : State) (ev : UEnt) (L : List ℕ) : State :=
  { unf := nextUnf c s.unf ((ev.id, sigOf (c.tab ev.id) L) :: s.syn) ev L.length
    syn := (ev.id, sigOf (c.tab ev.id) L) :: s.syn
    spent := s.spent + L.length
    acc := s.acc ||| bitsOf (c.tab ev.id) L }

theorem nextUnf_eq (c : Ctx) (unf : List UEnt) (syn' : List (ℕ × Array ℕ)) (ev : UEnt) (wt : ℕ) :
    nextUnf c unf syn' ev wt =
      (unf.filter fun eu => eu.id != ev.id).map fun eu =>
        ({ id := eu.id
           lo := max (max eu.lo (evFloor wt ev.prio eu.prio eu.id ev.id))
             (slFloor c (unf.filter fun eu => eu.id != ev.id) syn' eu.id)
           prio := prioOf c (unf.filter fun eu => eu.id != ev.id) eu.id } : UEnt) := rfl

theorem mem_nextUnf {c : Ctx} {unf : List UEnt} {syn' : List (ℕ × Array ℕ)} {ev : UEnt} {wt : ℕ}
    {eu' : UEnt} (h : eu' ∈ nextUnf c unf syn' ev wt) :
    ∃ eu ∈ unf, eu.id ≠ ev.id ∧ eu'.id = eu.id ∧
      eu'.lo = max (max eu.lo (evFloor wt ev.prio eu.prio eu.id ev.id))
        (slFloor c (unf.filter fun eu => eu.id != ev.id) syn' eu.id) := by
  rw [nextUnf_eq] at h
  obtain ⟨eu, heu, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 heu
  exact ⟨eu, h1, bne_iff_ne.1 h2, rfl, rfl⟩

theorem mem_nextUnf_of {c : Ctx} {unf : List UEnt} {syn' : List (ℕ × Array ℕ)} {ev : UEnt}
    {wt : ℕ} {eu : UEnt} (h : eu ∈ unf) (hne : eu.id ≠ ev.id) :
    ∃ eu' ∈ nextUnf c unf syn' ev wt, eu'.id = eu.id := by
  rw [nextUnf_eq]
  exact ⟨_, List.mem_map.2 ⟨eu, List.mem_filter.2 ⟨h, bne_iff_ne.2 hne⟩, rfl⟩, rfl⟩

theorem sumW_nextUnf (X : ℕ → List ℕ) (c : Ctx) (unf : List UEnt) (syn' : List (ℕ × Array ℕ))
    (ev : UEnt) (wt : ℕ) : sumW X (nextUnf c unf syn' ev wt) = sumOthers X ev.id unf := by
  rw [nextUnf_eq]
  refine sumW_filter_map X ev.id _ ?_ unf
  intro eu
  rfl

theorem isUnf_rest {unf : List UEnt} {v u : ℕ}
    (h : isUnf (unf.filter fun eu => eu.id != v) u = false) (huv : u ≠ v) :
    isUnf unf u = false := by
  rw [isUnf_false] at h ⊢
  intro e he heq
  exact h e (List.mem_filter.2 ⟨he, bne_iff_ne.2 (by rw [heq]; exact huv)⟩) heq

theorem isUnf_nextUnf {c : Ctx} {unf : List UEnt} {syn' : List (ℕ × Array ℕ)} {ev : UEnt}
    {wt u : ℕ} (h : isUnf (nextUnf c unf syn' ev wt) u = false) :
    isUnf (unf.filter fun eu => eu.id != ev.id) u = false := by
  rw [isUnf_false] at h ⊢
  intro e he heq
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  obtain ⟨eu', heu', hid⟩ :=
    mem_nextUnf_of (c := c) (syn' := syn') (wt := wt) h1 (bne_iff_ne.1 h2)
  exact h eu' heu' (hid.trans heq)

/-- The stored syndromes after slice `ev` received (a permutation of) its word of `X`. -/
theorem syn_next {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} {s : State} (hs : Agrees c W X s)
    {ev : UEnt} {L : List ℕ} (hL : L.Perm (X ev.id)) :
    ∀ v, v < c.NS → isUnf (s.unf.filter fun eu => eu.id != ev.id) v = false →
      ∀ e, e < (c.tab v).E →
        (lookupSyn ((ev.id, sigOf (c.tab ev.id) L) :: s.syn) v).getD e 0 =
          sigCell (c.tab v) (X v) e := by
  intro v hv hfix e he
  by_cases hve : ev.id = v
  · subst hve
    have h1 : lookupSyn ((ev.id, sigOf (c.tab ev.id) L) :: s.syn) ev.id =
        sigOf (c.tab ev.id) L := by
      simp only [lookupSyn, ↓reduceIte]
    rw [h1, sigOf_getD _ _ he]
    exact sigCell_perm _ _ hL
  · have h1 : lookupSyn ((ev.id, sigOf (c.tab ev.id) L) :: s.syn) v = lookupSyn s.syn v := by
      simp only [lookupSyn, hve, ↓reduceIte]
    rw [h1]
    exact hs.syn v hv (isUnf_rest hfix (fun h => hve h.symm)) e he

theorem nextState_length {c : Ctx} {s : State} {ev : UEnt} {L : List ℕ} (hev : ev ∈ s.unf) :
    (nextState c s ev L).unf.length < s.unf.length := by
  show (nextUnf c s.unf _ ev L.length).length < s.unf.length
  rw [nextUnf_eq, List.length_map, List.length_filter_lt_length_iff_exists]
  exact ⟨ev, hev, by simp⟩

/-- **One step along the path of `X`** (invariant I of section 3.3 of the catalogue). -/
theorem agrees_next {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X)
    {s : State} (hs : Agrees c W X s) {ev : UEnt}
    (hev : LeastAt s.unf (fun v => (X v).length) ev) {L : List ℕ} (hL : L.Perm (X ev.id)) :
    Agrees c W X (nextState c s ev L) := by
  have hlen : L.length = (X ev.id).length := hL.length_eq
  have hsyn := syn_next hs hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eu' heu'
    obtain ⟨eu, heu, hne, hid, hlo⟩ := mem_nextUnf heu'
    obtain ⟨h1, h2, h3⟩ := hs.ent eu heu
    rw [hid, hlo]
    refine ⟨h1, h2, max_le (max_le h3 ?_) ?_⟩
    · rw [hlen]
      exact evFloor_le_of_least hev heu hne
    · exact slFloor_le ht h1 (hX.lt _) h2 (fun e he => tgt_known ht hX hsyn h1 he)
  · intro v hv hfix e he
    exact hsyn v hv (isUnf_nextUnf hfix) e he
  · show s.spent + L.length + sumW X (nextUnf c s.unf _ ev L.length) ≤ W
    rw [sumW_nextUnf, hlen]
    have h1 := sumOthers_add_le X ev s.unf hev.1
    have h2 := hs.budget
    omega
  · intro g
    show _ ↔ ((s.acc ||| bitsOf (c.tab ev.id) L).testBit g = true ∨
      ∃ eu ∈ nextUnf c s.unf ((ev.id, sigOf (c.tab ev.id) L) :: s.syn) ev L.length,
        ∃ l ∈ X eu.id, (c.tab eu.id).q l = g)
    rw [hs.acc g, Nat.testBit_or, Bool.or_eq_true, Bridge.testBit_bitsOf]
    constructor
    · rintro (h | ⟨eu, heu, l, hl, hq⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hid : eu.id = ev.id
        · rw [hid] at hl hq
          exact Or.inl (Or.inr ⟨l, hL.mem_iff.2 hl, hq⟩)
        · obtain ⟨eu', heu', hid'⟩ := mem_nextUnf_of (c := c)
            (syn' := (ev.id, sigOf (c.tab ev.id) L) :: s.syn) (wt := L.length) heu hid
          refine Or.inr ⟨eu', heu', l, ?_, ?_⟩
          · rw [hid']
            exact hl
          · rw [hid']
            exact hq
    · rintro ((h | ⟨l, hl, hq⟩) | ⟨eu', heu', l, hl, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ev, hev.1, l, hL.mem_iff.1 hl, hq⟩
      · obtain ⟨eu, heu, -, hid, -⟩ := mem_nextUnf heu'
        rw [hid] at hl hq
        exact Or.inr ⟨eu, heu, l, hl, hq⟩

/-- The weight of `X` on the least slice is feasible, hence at most the cap. -/
theorem feas_target {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} {s : State} (hs : Agrees c W X s)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev) :
    feas W s ev (X ev.id).length = true := by
  rw [feas_iff]
  have h1 := needOthers_le X ev (X ev.id).length s.unf
    (fun eu heu hne => max_le (hs.ent eu heu).2.2 (evFloor_le_of_least hev heu hne))
  have h2 := sumOthers_add_le X ev s.unf hev.1
  have h3 := hs.budget
  omega

/-! ### `bad` never decreases -/

theorem accept_mono (c : Ctx) (W : ℕ) (k : State → Stats → Stats)
    (hk : ∀ s st, st.bad ≤ (k s st).bad) (s : State) (ev : UEnt) (L : List ℕ) (st : Stats) :
    st.bad ≤ (accept c W k s ev L st).bad := by
  simp only [accept]
  split
  · exact Nat.le_refl _
  · split
    · split
      · exact Nat.le_refl _
      · exact hk _ _
    · exact Nat.le_refl _

theorem listing_mono (t : SliceTab) (K : List ℕ) (emit : List ℕ → Stats → Stats)
    (hemit : ∀ L a, a.bad ≤ (emit L a).bad) (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban)
    (a : Stats) : a.bad ≤ (listing t K emit Stats.tick left sig w ban a).bad :=
  listing_pers t K emit Stats.tick (fun a' => a.bad ≤ a'.bad)
    (fun L a' h => le_trans h (hemit L a')) (fun _ h => h) left sig w ban a (Nat.le_refl _)

theorem expand_mono (c : Ctx) (W : ℕ) (k : State → Stats → Stats)
    (hk : ∀ s st, st.bad ≤ (k s st).bad) (s : State) (ev : UEnt) (st : Stats) :
    st.bad ≤ (expand c W k s ev st).bad := by
  simp only [expand]
  split
  · exact Nat.le_refl _
  · exact listing_mono _ _ _ (fun L a => accept_mono c W k hk s ev L a) _ _ _ _ _

theorem foldl_mono {β : Type} (g : β → Stats → Stats) (hg : ∀ x st, st.bad ≤ (g x st).bad) :
    ∀ (l : List β) (st : Stats), st.bad ≤ (l.foldl (fun st' x => g x st') st).bad := by
  intro l
  induction l with
  | nil =>
    intro st
    exact Nat.le_refl _
  | cons a r ih =>
    intro st
    rw [List.foldl_cons]
    exact le_trans (hg a st) (ih _)

theorem leaf_mono (c : Ctx) (s : State) (st : Stats) : st.bad ≤ (leaf c s st).bad := by
  unfold leaf
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem search_mono (c : Ctx) (W : ℕ) :
    ∀ (d : ℕ) (s : State) (st : Stats), st.bad ≤ (search c W d s st).bad := by
  intro d
  induction d with
  | zero =>
    intro s st
    simp only [search]
    split
    · exact leaf_mono c s st.node
    · exact Nat.le_succ _
  | succ d ih =>
    intro s st
    simp only [search]
    split
    · exact leaf_mono c s st.node
    · exact foldl_mono (fun ev st' => expand c W (search c W d) s ev st')
        (fun ev st' => expand_mono c W _ ih s ev st') s.unf st.node

theorem foldl_bad {β : Type} (g : β → Stats → Stats) (hg : ∀ x st, st.bad ≤ (g x st).bad) :
    ∀ (l : List β) (st : Stats), (l.foldl (fun st' x => g x st') st).bad = 0 →
      ∀ x ∈ l, ∃ st', (g x st').bad = 0 := by
  intro l
  induction l with
  | nil =>
    intro st _ x hx
    exact absurd hx List.not_mem_nil
  | cons a r ih =>
    intro st h x hx
    rw [List.foldl_cons] at h
    rcases List.mem_cons.1 hx with h1 | h1
    · refine ⟨st, ?_⟩
      rw [h1]
      have h2 := foldl_mono g hg r (g a st)
      omega
    · exact ih _ h x h1

/-! ### Following `X` through the search -/

theorem leaf_est {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} {s : State} (hs : Agrees c W X s)
    (hunf : s.unf = []) {st : Stats} (h : (leaf c s st).bad = 0) :
    inSpan c (fullMask c X) = true := by
  have hacc : fullMask c X = s.acc := by
    apply Nat.eq_of_testBit_eq
    intro g
    have h1 := hs.acc g
    rw [hunf] at h1
    apply Bool.eq_iff_iff.2
    rw [h1]
    constructor
    · rintro (h2 | ⟨eu, heu, -⟩)
      · exact h2
      · exact absurd heu List.not_mem_nil
    · exact Or.inl
  unfold leaf at h
  split at h
  · rename_i h3
    rw [hacc]
    exact h3
  · exact absurd h (Nat.succ_ne_zero _)

/-- `accept` lets the word of `X` of the least slice pass. -/
theorem accept_est {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X)
    (k : State → Stats → Stats) {s : State} (hs : Agrees c W X s)
    (hk : ∀ s' st, s'.unf.length < s.unf.length → Agrees c W X s' → (k s' st).bad = 0 →
      inSpan c (fullMask c X) = true)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev) {L : List ℕ}
    (hL : L.Perm (X ev.id)) {st : Stats} (h : (accept c W k s ev L st).bad = 0) :
    inSpan c (fullMask c X) = true := by
  have hlen : L.length = (X ev.id).length := hL.length_eq
  obtain ⟨hid, -, hlo⟩ := hs.ent ev hev.1
  have hag := agrees_next ht hX hs hev hL
  have hb1 := sumOthers_add_le X ev s.unf hev.1
  have hbud := hs.budget
  simp only [accept] at h
  split at h
  · rename_i hc
    exfalso
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    omega
  · split at h
    · split at h
      · rename_i hc
        exfalso
        have h3 : sumLo (nextUnf c s.unf ((ev.id, sigOf (c.tab ev.id) L) :: s.syn) ev L.length)
            ≤ sumW X (nextState c s ev L).unf :=
          sumLo_le_sumW X (nextState c s ev L).unf (fun eu heu => (hag.ent eu heu).2.2)
        have h4 : s.spent + L.length + sumW X (nextState c s ev L).unf ≤ W := hag.budget
        omega
      · exact hk (nextState c s ev L) st (nextState_length hev.1) hag h
    · rename_i hc
      exfalso
      apply hc
      rw [List.all_eq_true]
      intro e he
      rw [beq_iff_eq, sigOf_getD _ _ (mem_knownCells.1 he).1, sigCell_perm _ _ hL]
      exact (tgt_known ht hX hs.syn hid he).symm

/-- The listing of the least slice, with `accept` as continuation, reaches the word of `X`. -/
theorem listing_accept_est {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X)
    (k : State → Stats → Stats) (hkm : ∀ s st, st.bad ≤ (k s st).bad) {s : State}
    (hs : Agrees c W X s)
    (hk : ∀ s' st, s'.unf.length < s.unf.length → Agrees c W X s' → (k s' st).bad = 0 →
      inSpan c (fullMask c X) = true)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev)
    (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban) (st : Stats) (T : List ℕ)
    (hTw : (T ++ w).Perm (X ev.id)) (hnd : T.Nodup) (hban : ∀ l ∈ T, ban.mem l = false)
    (hlen : T.length ≤ left)
    (hcl : ∀ e ∈ knownCells c s.unf ev.id, sig.getD e 0 = sigCell (c.tab ev.id) T e)
    (h : (listing (c.tab ev.id) (knownCells c s.unf ev.id) (accept c W k s ev) Stats.tick left
      sig w ban st).bad = 0) :
    inSpan c (fullMask c X) = true := by
  obtain ⟨hid, -, -⟩ := hs.ent ev hev.1
  have hTlt : ∀ l ∈ T, l < (c.tab ev.id).nQ := fun l hl =>
    hX.lt ev.id l (hTw.mem_iff.1 (List.mem_append_left w hl))
  have key := listing_compl (c.tab ev.id) (knownCells c s.unf ev.id) (accept c W k s ev)
    Stats.tick
    (fun e he => (mem_knownCells.1 he).1)
    (fun e he l hl => (cols_all ht.cols hid he hl).1)
    (fun e he l hl => (cols_all ht.cols hid he hl).2.2)
    (misc_facts ht.misc hid).1
    (fun L a => L.Perm (X ev.id) → a.bad = 0 → inSpan c (fullMask c X) = true)
    (fun L L' a hp hw hp' hb => hw (hp.trans hp') hb)
    (fun L a hp hb => accept_est ht hX k hs hk hev hp hb)
    (fun L L' a hw hp hb => hw hp (by
      have h1 := accept_mono c W k hkm s ev L' a
      omega))
    (fun L a hw hp hb => hw hp hb)
    left sig w ban st T hnd hTlt hban hlen hcl
  exact key hTw h

theorem expand_est {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X)
    (k : State → Stats → Stats) (hkm : ∀ s st, st.bad ≤ (k s st).bad) {s : State}
    (hs : Agrees c W X s)
    (hk : ∀ s' st, s'.unf.length < s.unf.length → Agrees c W X s' → (k s' st).bad = 0 →
      inSpan c (fullMask c X) = true)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev) {st : Stats}
    (h : (expand c W k s ev st).bad = 0) : inSpan c (fullMask c X) = true := by
  obtain ⟨hid, -, hlo⟩ := hs.ent ev hev.1
  have hcap : (X ev.id).length ≤ capFor W s ev := le_capFor (feas_target hs hev)
  simp only [expand] at h
  split at h
  · exfalso
    omega
  · refine listing_accept_est ht hX k hkm hs hk hev _ _ [] _ st (X ev.id) (by simp) ?_ ?_ hcap
      ?_ h
    · exact (hX.sorted ev.id).imp (fun h => Nat.ne_of_lt h)
    · intro l _
      show (decide (l < 0) || (c.tab ev.id).ban0.getD l false) = false
      rw [(misc_facts ht.misc hid).2 l]
      simp
    · intro e he
      rw [targetArr_getD c s ev.id (mem_knownCells.1 he).1, (mem_knownCells.1 he).2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact tgt_known ht hX hs.syn hid he

/-- **Below a state that agrees with `X`, the search reaches the leaf of `X`.** -/
theorem search_est {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X) :
    ∀ (d : ℕ) (s : State) (st : Stats), s.unf.length ≤ d → Agrees c W X s →
      (search c W d s st).bad = 0 → inSpan c (fullMask c X) = true := by
  intro d
  induction d with
  | zero =>
    intro s st hlen hs h
    have hunf : s.unf = [] := by
      cases hu : s.unf with
      | nil => rfl
      | cons a r =>
        rw [hu, List.length_cons] at hlen
        omega
    simp only [search, hunf, List.isEmpty_nil, ↓reduceIte] at h
    exact leaf_est hs hunf h
  | succ d ih =>
    intro s st hlen hs h
    by_cases hunf : s.unf = []
    · simp only [search, hunf, List.isEmpty_nil, ↓reduceIte] at h
      exact leaf_est hs hunf h
    · have hemp : s.unf.isEmpty = false := by
        cases hu : s.unf with
        | nil => exact absurd hu hunf
        | cons a r => rfl
      simp only [search, hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ev, hev⟩ := exists_least (fun v => (X v).length) s.unf hunf
      obtain ⟨st', hst'⟩ := foldl_bad (fun ev st' => expand c W (search c W d) s ev st')
        (fun ev st' => expand_mono c W _ (search_mono c W d) s ev st') s.unf st.node h ev hev.1
      exact expand_est ht hX (search c W d) (search_mono c W d) hs
        (fun s' st'' hl hag hb => ih s' st'' (by omega) hag hb) hev hst'

/-! ### The root state -/

/-- The entry of slice `v` in the root state of the active set `A`. -/
def rootEnt (c : Ctx) (A : List ℕ) (v : ℕ) : UEnt :=
  { id := v
    lo := slFloor c (A.map fun v => ({ id := v, lo := 1, prio := 0 } : UEnt)) [] v
    prio := prioOf c (A.map fun v => ({ id := v, lo := 1, prio := 0 } : UEnt)) v }

theorem rootState_unf (c : Ctx) (A : List ℕ) : (rootState c A).unf = A.map (rootEnt c A) := by
  show ((A.map fun v => ({ id := v, lo := 1, prio := 0 } : UEnt)).map _) = _
  rw [List.map_map]
  rfl

theorem isUnf_map_id {A : List ℕ} (g : ℕ → UEnt) (hg : ∀ v, (g v).id = v) {u : ℕ} :
    isUnf (A.map g) u = true ↔ u ∈ A := by
  rw [isUnf_true]
  constructor
  · rintro ⟨e, he, heq⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    rw [hg] at heq
    rw [← heq]
    exact hv
  · intro hu
    exact ⟨g u, List.mem_map.2 ⟨u, hu, rfl⟩, hg u⟩

theorem mem_activeOf {c : Ctx} {X : ℕ → List ℕ} {v : ℕ} :
    v ∈ activeOf c X ↔ v < c.NS ∧ X v ≠ [] := by
  unfold activeOf
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rw [h] at h2
    simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases hx : X v with
    | nil => exact absurd hx h2
    | cons a r => rfl

theorem root_agrees {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X) :
    Agrees c W X (rootState c (activeOf c X)) := by
  have hunf := rootState_unf c (activeOf c X)
  have hmem : ∀ eu ∈ (rootState c (activeOf c X)).unf,
      ∃ v ∈ activeOf c X, eu = rootEnt c (activeOf c X) v := by
    intro eu heu
    rw [hunf] at heu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 heu
    exact ⟨v, hv, rfl⟩
  have hsyn0 : ∀ unf : List UEnt, (∀ v, isUnf unf v = false → v ∉ activeOf c X) →
      ∀ v, v < c.NS → isUnf unf v = false → ∀ e, e < (c.tab v).E →
        (lookupSyn [] v).getD e 0 = sigCell (c.tab v) (X v) e := by
    intro unf hu v hv hfix e _
    have hXv : X v = [] := by
      by_contra hne
      exact hu v hfix (mem_activeOf.2 ⟨hv, hne⟩)
    rw [hXv, sigCell_nil]
    show (#[] : Array ℕ).getD e 0 = 0
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eu heu
    obtain ⟨v, hv, rfl⟩ := hmem eu heu
    obtain ⟨hv1, hv2⟩ := mem_activeOf.1 hv
    have hpos : 1 ≤ (X v).length := by
      cases hx : X v with
      | nil => exact absurd hx hv2
      | cons a r =>
        rw [List.length_cons]
        omega
    refine ⟨hv1, hpos, ?_⟩
    show slFloor c _ [] v ≤ (X v).length
    apply slFloor_le ht hv1 (hX.lt v) hpos
    intro e he
    apply tgt_known ht hX (hsyn0 _ ?_) hv1 he
    intro u hu hact
    have h1 := (isUnf_map_id (fun v => ({ id := v, lo := 1, prio := 0 } : UEnt))
      (fun _ => rfl)).2 hact
    rw [hu] at h1
    exact Bool.noConfusion h1
  · intro v hv hfix e he
    apply hsyn0 _ ?_ v hv hfix e he
    intro u hu hact
    have h1 := (isUnf_map_id (rootEnt c (activeOf c X)) (fun _ => rfl)).2 hact
    rw [← hunf, hu] at h1
    exact Bool.noConfusion h1
  · show 0 + sumW X (rootState c (activeOf c X)).unf ≤ W
    rw [hunf, sumW_map X _ (fun _ => rfl)]
    have h1 := sum_filter_le (fun v => (X v).length) (fun v => !(X v).isEmpty) (List.range c.NS)
    have h2 := hX.weight
    show 0 + ((List.filter (fun v => !(X v).isEmpty) (List.range c.NS)).map
      fun v => (X v).length).sum ≤ W
    omega
  · intro g
    show _ ↔ (Nat.testBit 0 g = true ∨
      ∃ eu ∈ (rootState c (activeOf c X)).unf, ∃ l ∈ X eu.id, (c.tab eu.id).q l = g)
    rw [Bridge.testBit_fullMask, Nat.zero_testBit]
    constructor
    · rintro ⟨v, hv, l, hl, hq⟩
      refine Or.inr ⟨rootEnt c (activeOf c X) v, ?_, l, hl, hq⟩
      rw [hunf]
      refine List.mem_map.2 ⟨v, mem_activeOf.2 ⟨hv, fun h => ?_⟩, rfl⟩
      rw [h] at hl
      exact absurd hl List.not_mem_nil
    · rintro (h | ⟨eu, heu, l, hl, hq⟩)
      · exact absurd h Bool.false_ne_true
      · obtain ⟨v, hv, rfl⟩ := hmem eu heu
        exact ⟨v, (mem_activeOf.1 hv).1, l, hl, hq⟩

/-! ### The jobs -/

theorem filter_mem_subLists (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subLists l := by
  intro l
  induction l with
  | nil => simp [subLists]
  | cons x r ih =>
    simp only [subLists]
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp]
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, ih, rfl⟩)
    · rw [List.filter_cons_of_neg hp]
      exact List.mem_append_right _ ih

theorem find_map_id (g : ℕ → UEnt) (hg : ∀ v, (g v).id = v) :
    ∀ (A : List ℕ) (v : ℕ), v ∈ A → (A.map g).find? (fun e => e.id == v) = some (g v) := by
  intro A
  induction A with
  | nil =>
    intro v hv
    exact absurd hv List.not_mem_nil
  | cons a r ih =>
    intro v hv
    rw [List.map_cons]
    by_cases hav : a = v
    · rw [hav, List.find?_cons_of_pos (by simp [hg])]
    · rw [List.find?_cons_of_neg (by simp [hg, hav])]
      exact ih v ((List.mem_cons.1 hv).resolve_left (fun h => hav h.symm))

theorem mem_jobsOf {c : Ctx} {W : ℕ} {A : List ℕ} {ev : UEnt} {q p : ℕ}
    (hA : A ∈ subLists (List.range c.NS)) (hadm : admissible c A = true)
    (hev : ev ∈ (rootState c A).unf) (hcap : ¬ capFor W (rootState c A) ev < ev.lo)
    (hq : q ∈ rootQs c ev.id)
    (hp : p = 0 ∨ (¬ capFor W (rootState c A) ev < 2 ∧ p < (c.tab ev.id).nQ ∧ q < p)) :
    (⟨A, ev.id, q, p⟩ : Job) ∈ jobsOf c W := by
  unfold jobsOf
  rw [List.mem_flatMap]
  refine ⟨A, List.mem_filter.2 ⟨hA, hadm⟩, ?_⟩
  show _ ∈ (rootState c A).unf.flatMap _
  rw [List.mem_flatMap]
  refine ⟨ev, hev, ?_⟩
  show _ ∈ (if capFor W (rootState c A) ev < ev.lo then [] else _)
  rw [ite_eq_right hcap, List.mem_flatMap]
  refine ⟨q, hq, ?_⟩
  rcases hp with hp | ⟨h2, hpn, hqp⟩
  · rw [hp]
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [ite_eq_right h2, List.mem_filterMap]
    exact ⟨p, List.mem_range.2 hpn, by rw [ite_eq_left hqp]⟩

theorem runJob_eq {c : Ctx} {W : ℕ} {job : Job} {st : Stats} {ev : UEnt}
    (hfind : (rootState c job.act).unf.find? (fun e => e.id == job.v) = some ev) :
    runJob c W job st =
      if job.p = 0 then
        accept c W (search c W (rootState c job.act).unf.length) (rootState c job.act) ev
          [job.q] st
      else if capFor W (rootState c job.act) ev < 2 then st
      else
        listing (c.tab ev.id) (knownCells c (rootState c job.act).unf ev.id)
          (accept c W (search c W (rootState c job.act).unf.length) (rootState c job.act) ev)
          Stats.tick (capFor W (rootState c job.act) ev - 2)
          (xorSig (c.tab ev.id).E
            (xorSig (c.tab ev.id).E (targetArr c (rootState c job.act) ev.id)
              ((c.tab ev.id).col.getD job.q #[]))
            ((c.tab ev.id).col.getD job.p #[]))
          [job.p, job.q] ⟨job.p + 1, (c.tab ev.id).ban0⟩ st := by
  unfold runJob
  simp only [hfind]

/-- **Completeness of the search.**  If every job ends with `bad = 0`, the union of the slice
words of a family `X` with the properties `Target c W X` passed the span test. -/
theorem search_complete {c : Ctx} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs c) (hX : Target c W X)
    (hjobs : ∀ job ∈ jobsOf c W, (runJob c W job {}).bad = 0) :
    inSpan c (fullMask c X) = true := by
  have hs := root_agrees ht hX
  have hunf := rootState_unf c (activeOf c X)
  have hAne : activeOf c X ≠ [] := by
    intro h
    have h1 := hX.adm
    rw [h] at h1
    simp [admissible] at h1
  have hune : (rootState c (activeOf c X)).unf ≠ [] := by
    rw [hunf]
    intro h
    exact hAne (List.map_eq_nil_iff.1 h)
  obtain ⟨ev, hev⟩ := exists_least (fun v => (X v).length) _ hune
  obtain ⟨hid, hpos, hlo⟩ := hs.ent ev hev.1
  have hcap : (X ev.id).length ≤ capFor W (rootState c (activeOf c X)) ev :=
    le_capFor (feas_target hs hev)
  have hevEq : ev = rootEnt c (activeOf c X) ev.id ∧ ev.id ∈ activeOf c X := by
    have h1 := hev.1
    rw [hunf] at h1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
    exact ⟨rfl, hv⟩
  have hfind : (rootState c (activeOf c X)).unf.find? (fun e => e.id == ev.id) = some ev := by
    rw [hunf, find_map_id _ (fun _ => rfl) _ _ hevEq.2]
    exact congrArg some hevEq.1.symm
  have hsorted := hX.sorted ev.id
  have hk : ∀ s' st, s'.unf.length < (rootState c (activeOf c X)).unf.length →
      Agrees c W X s' →
      (search c W (rootState c (activeOf c X)).unf.length s' st).bad = 0 →
      inSpan c (fullMask c X) = true :=
    fun s' st hl hag hb => search_est ht hX _ s' st (Nat.le_of_lt hl) hag hb
  have hncap : ¬ capFor W (rootState c (activeOf c X)) ev < ev.lo := by omega
  rcases hXe : X ev.id with _ | ⟨q, r⟩
  · rw [hXe] at hpos
    exact absurd hpos (Nat.not_succ_le_zero 0)
  · have hqlt : q < (c.tab ev.id).nQ := hX.lt ev.id q (by rw [hXe]; exact List.mem_cons_self)
    have hq : q ∈ rootQs c ev.id := by
      unfold rootQs
      rw [List.mem_filter, List.mem_range]
      refine ⟨hqlt, ?_⟩
      cases hsh : c.shift with
      | false => rfl
      | true =>
        obtain ⟨q', r', h1, h2⟩ := hX.normal ev hev hsh
        rw [hXe] at h1
        have h3 : q = q' := (List.cons.inj h1).1
        rw [h3]
        simp [h2]
    rcases r with _ | ⟨p, r'⟩
    · have hjob := hjobs _ (mem_jobsOf
        (show activeOf c X ∈ subLists (List.range c.NS) from filter_mem_subLists _ _) hX.adm
        hev.1 hncap hq (Or.inl rfl))
      rw [runJob_eq hfind] at hjob
      simp only [↓reduceIte] at hjob
      exact accept_est ht hX _ hs hk hev (by simp [hXe]) hjob
    · rw [hXe] at hsorted hcap
      obtain ⟨hq1, hs2⟩ := List.pairwise_cons.1 hsorted
      obtain ⟨hp1, hs3⟩ := List.pairwise_cons.1 hs2
      have hqp : q < p := hq1 p List.mem_cons_self
      have hplt : p < (c.tab ev.id).nQ := hX.lt ev.id p (by rw [hXe]; simp)
      simp only [List.length_cons] at hcap
      have hcap2 : ¬ capFor W (rootState c (activeOf c X)) ev < 2 := by omega
      have hjob := hjobs _ (mem_jobsOf (p := p)
        (show activeOf c X ∈ subLists (List.range c.NS) from filter_mem_subLists _ _) hX.adm
        hev.1 hncap hq (Or.inr ⟨hcap2, hplt, hqp⟩))
      rw [runJob_eq hfind] at hjob
      have hp0 : ¬ p = 0 := by omega
      simp only [hp0, hcap2, ↓reduceIte] at hjob
      refine listing_accept_est ht hX _ (search_mono c W _) hs hk hev _ _ [p, q] _ {} r' ?_ ?_
        ?_ ?_ ?_ hjob
      · rw [hXe]
        exact List.perm_append_comm.trans (List.Perm.swap q p r')
      · exact hs3.imp (fun h => Nat.ne_of_lt h)
      · intro l hl
        show (decide (l < p + 1) || (c.tab ev.id).ban0.getD l false) = false
        rw [(misc_facts ht.misc hid).2 l]
        have h1 := hp1 l hl
        simp
        omega
      · omega
      · intro e he
        have heE := (mem_knownCells.1 he).1
        rw [xorSig_getD _ _ _ heE, xorSig_getD _ _ _ heE, targetArr_getD c _ ev.id heE,
          (mem_knownCells.1 he).2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [tgt_known ht hX hs.syn hid he, hXe, sigCell_cons, sigCell_cons]
        exact xor_cancel3 _ _ _

end QEDVerify.Check08
