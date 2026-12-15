/-
Verified checker, generation 2: the search is complete (`search_complete2`).

As `Check08Search.lean` (generation 1), with the invariant `Agrees` of generation 1, and:
* the floors use `slFloor2` (`slFloor2_le`);
* `accept2` also applies the stabilizer-majority test, which a minimum-weight logical passes
  (`Target2.maj`, `majOK_target`);
* the listing is `listing2` (`listing2_compl`);
* an active set that is a single slice is handled by the kernel bases (`pure_complete`).
-/
import QEDVerify.Check08v2Listing

namespace QEDVerify.Check08v2

open QEDVerify QEDVerify.Check08

/-! ### What the search uses about the tables and about the target -/

structure Tabs2 (c : Ctx2) : Prop where
  base : Tabs c.base
  adj : chkAdj c = true
  kern : chkKern c = true
  acert : chkAcert c = true
  dict : DictOK c

/-- What the search of generation 2 uses about the family `X` of slice words. -/
structure Target2 (c : Ctx2) (W : ℕ) (X : ℕ → List ℕ) : Prop where
  sorted : ∀ v, (X v).Pairwise (· < ·)
  lt : ∀ v, ∀ l ∈ X v, l < (c.base.tab v).nQ
  cells : ∀ v, v < c.base.NS → ∀ e, e < (c.base.tab v).E →
    sigCell (c.base.tab v) (X v) e =
      sigCell (c.base.tab ((c.base.tab v).neiAt e)) (X ((c.base.tab v).neiAt e))
        ((c.base.tab v).revAt e)
  weight : ((List.range c.base.NS).map fun v => (X v).length).sum ≤ W
  adm : admissible c.base (activeOf c.base X) = true
  normal : ∀ ev, LeastAt (rootState2 c (activeOf c.base X)).unf (fun v => (X v).length) ev →
    c.base.shift = true → ∃ q r, X ev.id = q :: r ∧ q % c.base.M = 0
  /-- stabilizer majority: no stabilizer row is met in more than half of its qubits -/
  maj : ∀ h, 2 * ((c.srows.getD h []).countP fun g => (fullMask c.base X).testBit g) ≤
    (c.srows.getD h []).length

theorem nodup_of_sorted {l : List ℕ} (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp (fun h => Nat.ne_of_lt h)

theorem tgt_known2 {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X)
    {unf : List UEnt} {syn : List (ℕ × Array ℕ)}
    (hsyn : ∀ v, v < c.base.NS → isUnf unf v = false → ∀ e, e < (c.base.tab v).E →
      (lookupSyn syn v).getD e 0 = sigCell (c.base.tab v) (X v) e)
    {u e : ℕ} (hu : u < c.base.NS) (he : e ∈ knownCells c.base unf u) :
    tgtAt c.base syn u e = sigCell (c.base.tab u) (X u) e := by
  obtain ⟨heE, hfix⟩ := mem_knownCells.1 he
  obtain ⟨hn, hr, -, -, -⟩ := Bridge.pair_facts ht.base.pair hu heE
  unfold tgtAt
  rw [hsyn _ hn hfix _ hr]
  exact (hX.cells u hu e heE).symm

/-! ### The next state -/

def nextState2 (c : Ctx2) (s : State) (ev : UEnt) (L : List ℕ) : State :=
  { unf := nextUnf2 c s.unf ((ev.id, sigOf (c.base.tab ev.id) L) :: s.syn) ev L.length
    syn := (ev.id, sigOf (c.base.tab ev.id) L) :: s.syn
    spent := s.spent + L.length
    acc := s.acc ||| bitsOf (c.base.tab ev.id) L }

theorem nextUnf2_eq (c : Ctx2) (unf : List UEnt) (syn' : List (ℕ × Array ℕ)) (ev : UEnt)
    (wt : ℕ) :
    nextUnf2 c unf syn' ev wt =
      (unf.filter fun eu => eu.id != ev.id).map fun eu =>
        ({ id := eu.id
           lo := max (max eu.lo (evFloor wt ev.prio eu.prio eu.id ev.id))
             (slFloor2 c (unf.filter fun eu => eu.id != ev.id) syn' eu.id)
           prio := prioOf c.base (unf.filter fun eu => eu.id != ev.id) eu.id } : UEnt) := rfl

theorem mem_nextUnf2 {c : Ctx2} {unf : List UEnt} {syn' : List (ℕ × Array ℕ)} {ev : UEnt}
    {wt : ℕ} {eu' : UEnt} (h : eu' ∈ nextUnf2 c unf syn' ev wt) :
    ∃ eu ∈ unf, eu.id ≠ ev.id ∧ eu'.id = eu.id ∧
      eu'.lo = max (max eu.lo (evFloor wt ev.prio eu.prio eu.id ev.id))
        (slFloor2 c (unf.filter fun eu => eu.id != ev.id) syn' eu.id) := by
  rw [nextUnf2_eq] at h
  obtain ⟨eu, heu, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 heu
  exact ⟨eu, h1, bne_iff_ne.1 h2, rfl, rfl⟩

theorem mem_nextUnf2_of {c : Ctx2} {unf : List UEnt} {syn' : List (ℕ × Array ℕ)} {ev : UEnt}
    {wt : ℕ} {eu : UEnt} (h : eu ∈ unf) (hne : eu.id ≠ ev.id) :
    ∃ eu' ∈ nextUnf2 c unf syn' ev wt, eu'.id = eu.id := by
  rw [nextUnf2_eq]
  exact ⟨_, List.mem_map.2 ⟨eu, List.mem_filter.2 ⟨h, bne_iff_ne.2 hne⟩, rfl⟩, rfl⟩

theorem sumW_nextUnf2 (X : ℕ → List ℕ) (c : Ctx2) (unf : List UEnt)
    (syn' : List (ℕ × Array ℕ)) (ev : UEnt) (wt : ℕ) :
    sumW X (nextUnf2 c unf syn' ev wt) = sumOthers X ev.id unf := by
  rw [nextUnf2_eq]
  refine sumW_filter_map X ev.id _ ?_ unf
  intro eu
  rfl

theorem isUnf_nextUnf2 {c : Ctx2} {unf : List UEnt} {syn' : List (ℕ × Array ℕ)} {ev : UEnt}
    {wt u : ℕ} (h : isUnf (nextUnf2 c unf syn' ev wt) u = false) :
    isUnf (unf.filter fun eu => eu.id != ev.id) u = false := by
  rw [isUnf_false] at h ⊢
  intro e he heq
  obtain ⟨h1, h2⟩ := List.mem_filter.1 he
  obtain ⟨eu', heu', hid⟩ :=
    mem_nextUnf2_of (c := c) (syn' := syn') (wt := wt) h1 (bne_iff_ne.1 h2)
  exact h eu' heu' (hid.trans heq)

theorem nextState2_length {c : Ctx2} {s : State} {ev : UEnt} {L : List ℕ} (hev : ev ∈ s.unf) :
    (nextState2 c s ev L).unf.length < s.unf.length := by
  show (nextUnf2 c s.unf _ ev L.length).length < s.unf.length
  rw [nextUnf2_eq, List.length_map, List.length_filter_lt_length_iff_exists]
  exact ⟨ev, hev, by simp⟩

theorem agrees_next2 {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X)
    {s : State} (hs : Agrees c.base W X s) {ev : UEnt}
    (hev : LeastAt s.unf (fun v => (X v).length) ev) {L : List ℕ} (hL : L.Perm (X ev.id)) :
    Agrees c.base W X (nextState2 c s ev L) := by
  have hlen : L.length = (X ev.id).length := hL.length_eq
  have hsyn := syn_next hs hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eu' heu'
    obtain ⟨eu, heu, hne, hid, hlo⟩ := mem_nextUnf2 heu'
    obtain ⟨h1, h2, h3⟩ := hs.ent eu heu
    rw [hid, hlo]
    refine ⟨h1, h2, max_le (max_le h3 ?_) ?_⟩
    · rw [hlen]
      exact evFloor_le_of_least hev heu hne
    · exact slFloor2_le ht.adj ht.base.cols h1 (nodup_of_sorted (hX.sorted _)) (hX.lt _) h2
        (fun e he => tgt_known2 ht hX hsyn h1 he)
  · intro v hv hfix e he
    exact hsyn v hv (isUnf_nextUnf2 hfix) e he
  · show s.spent + L.length + sumW X (nextUnf2 c s.unf _ ev L.length) ≤ W
    rw [sumW_nextUnf2, hlen]
    have h1 := sumOthers_add_le X ev s.unf hev.1
    have h2 := hs.budget
    omega
  · intro g
    show _ ↔ ((s.acc ||| bitsOf (c.base.tab ev.id) L).testBit g = true ∨
      ∃ eu ∈ nextUnf2 c s.unf ((ev.id, sigOf (c.base.tab ev.id) L) :: s.syn) ev L.length,
        ∃ l ∈ X eu.id, (c.base.tab eu.id).q l = g)
    rw [hs.acc g, Nat.testBit_or, Bool.or_eq_true, Bridge.testBit_bitsOf]
    constructor
    · rintro (h | ⟨eu, heu, l, hl, hq⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hid : eu.id = ev.id
        · rw [hid] at hl hq
          exact Or.inl (Or.inr ⟨l, hL.mem_iff.2 hl, hq⟩)
        · obtain ⟨eu', heu', hid'⟩ := mem_nextUnf2_of (c := c)
            (syn' := (ev.id, sigOf (c.base.tab ev.id) L) :: s.syn) (wt := L.length) heu hid
          refine Or.inr ⟨eu', heu', l, ?_, ?_⟩
          · rw [hid']
            exact hl
          · rw [hid']
            exact hq
    · rintro ((h | ⟨l, hl, hq⟩) | ⟨eu', heu', l, hl, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ev, hev.1, l, hL.mem_iff.1 hl, hq⟩
      · obtain ⟨eu, heu, -, hid, -⟩ := mem_nextUnf2 heu'
        rw [hid] at hl hq
        exact Or.inr ⟨eu, heu, l, hl, hq⟩

/-- The majority test passes for the words of the target. -/
theorem majOK_target {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (hX : Target2 c W X) {s : State}
    (hs : Agrees c.base W X s) {ev : UEnt} (hev : ev ∈ s.unf) {L : List ℕ}
    (hL : L.Perm (X ev.id)) :
    majOK c (c.base.tab ev.id) (s.acc ||| bitsOf (c.base.tab ev.id) L) L = true := by
  unfold majOK
  rw [List.all_eq_true]
  intro l _
  rw [List.all_eq_true]
  intro h _
  unfold overlapOK
  rw [decide_eq_true_eq]
  refine le_trans ?_ (hX.maj h)
  apply Nat.mul_le_mul_left
  apply List.countP_mono_left
  intro g _ hg
  rw [Nat.testBit_or, Bool.or_eq_true, Bridge.testBit_bitsOf] at hg
  rw [hs.acc g]
  rcases hg with hg | ⟨l', hl', hq⟩
  · exact Or.inl hg
  · exact Or.inr ⟨ev, hev, l', hL.mem_iff.1 hl', hq⟩

/-! ### `bad` never decreases -/

theorem accept2_mono (c : Ctx2) (W : ℕ) (k : State → Stats2 → Stats2)
    (hk : ∀ s st, st.bad ≤ (k s st).bad) (s : State) (ev : UEnt) (L : List ℕ) (st : Stats2) :
    st.bad ≤ (accept2 c W k s ev L st).bad := by
  simp only [accept2]
  split
  · exact Nat.le_refl _
  · split
    · split
      · exact Nat.le_refl _
      · split
        · exact hk _ _
        · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem listing2_mono (c : Ctx2) (v : ℕ) (K : List ℕ) (emit : List ℕ → Stats2 → Stats2)
    (hemit : ∀ L a, a.bad ≤ (emit L a).bad) (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban)
    (a : Stats2) : a.bad ≤ (listing2 c v K emit Stats2.tick left sig w ban a).bad :=
  listing2_pers c v K emit Stats2.tick (fun a' => a.bad ≤ a'.bad)
    (fun L a' h => le_trans h (hemit L a')) (fun _ h => h) left sig w ban a (Nat.le_refl _)

theorem expand2_mono (c : Ctx2) (W : ℕ) (k : State → Stats2 → Stats2)
    (hk : ∀ s st, st.bad ≤ (k s st).bad) (s : State) (ev : UEnt) (st : Stats2) :
    st.bad ≤ (expand2 c W k s ev st).bad := by
  simp only [expand2]
  split
  · exact Nat.le_refl _
  · exact listing2_mono _ _ _ _ (fun L a => accept2_mono c W k hk s ev L a) _ _ _ _ _

theorem foldl_mono2 {β : Type} (g : β → Stats2 → Stats2)
    (hg : ∀ x st, st.bad ≤ (g x st).bad) :
    ∀ (l : List β) (st : Stats2), st.bad ≤ (l.foldl (fun st' x => g x st') st).bad := by
  intro l
  induction l with
  | nil =>
    intro st
    exact Nat.le_refl _
  | cons a r ih =>
    intro st
    rw [List.foldl_cons]
    exact le_trans (hg a st) (ih _)

theorem leaf2_mono (c : Ctx2) (s : State) (st : Stats2) : st.bad ≤ (leaf2 c s st).bad := by
  unfold leaf2
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem search2_mono (c : Ctx2) (W : ℕ) :
    ∀ (d : ℕ) (s : State) (st : Stats2), st.bad ≤ (search2 c W d s st).bad := by
  intro d
  induction d with
  | zero =>
    intro s st
    simp only [search2]
    split
    · exact leaf2_mono c s st.node
    · exact Nat.le_succ _
  | succ d ih =>
    intro s st
    simp only [search2]
    split
    · exact leaf2_mono c s st.node
    · exact foldl_mono2 (fun ev st' => expand2 c W (search2 c W d) s ev st')
        (fun ev st' => expand2_mono c W _ ih s ev st') s.unf st.node

theorem foldl_bad2 {β : Type} (g : β → Stats2 → Stats2)
    (hg : ∀ x st, st.bad ≤ (g x st).bad) :
    ∀ (l : List β) (st : Stats2), (l.foldl (fun st' x => g x st') st).bad = 0 →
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
      have h2 := foldl_mono2 g hg r (g a st)
      omega
    · exact ih _ h x h1

/-! ### Following `X` through the search -/

theorem leaf2_est {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} {s : State} (hs : Agrees c.base W X s)
    (hunf : s.unf = []) {st : Stats2} (h : (leaf2 c s st).bad = 0) :
    inSpan c.base (fullMask c.base X) = true := by
  have hacc : fullMask c.base X = s.acc := by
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
  unfold leaf2 at h
  split at h
  · rename_i h3
    rw [hacc]
    exact h3
  · exact absurd h (Nat.succ_ne_zero _)

theorem accept2_est {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X)
    (k : State → Stats2 → Stats2) {s : State} (hs : Agrees c.base W X s)
    (hk : ∀ s' st, s'.unf.length < s.unf.length → Agrees c.base W X s' → (k s' st).bad = 0 →
      inSpan c.base (fullMask c.base X) = true)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev) {L : List ℕ}
    (hL : L.Perm (X ev.id)) {st : Stats2} (h : (accept2 c W k s ev L st).bad = 0) :
    inSpan c.base (fullMask c.base X) = true := by
  have hlen : L.length = (X ev.id).length := hL.length_eq
  obtain ⟨hid, -, hlo⟩ := hs.ent ev hev.1
  have hag := agrees_next2 ht hX hs hev hL
  have hb1 := sumOthers_add_le X ev s.unf hev.1
  have hbud := hs.budget
  simp only [accept2] at h
  split at h
  · rename_i hc
    exfalso
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    omega
  · split at h
    · split at h
      · rename_i hc
        exfalso
        have h3 : sumLo (nextUnf2 c s.unf ((ev.id, sigOf (c.base.tab ev.id) L) :: s.syn) ev
            L.length) ≤ sumW X (nextState2 c s ev L).unf :=
          sumLo_le_sumW X (nextState2 c s ev L).unf (fun eu heu => (hag.ent eu heu).2.2)
        have h4 : s.spent + L.length + sumW X (nextState2 c s ev L).unf ≤ W := hag.budget
        omega
      · split at h
        · exact hk (nextState2 c s ev L) st (nextState2_length hev.1) hag h
        · rename_i hc
          exact absurd (majOK_target hX hs hev.1 hL) hc
    · rename_i hc
      exfalso
      apply hc
      rw [List.all_eq_true]
      intro e he
      rw [beq_iff_eq, sigOf_getD _ _ (mem_knownCells.1 he).1, sigCell_perm _ _ hL]
      exact (tgt_known2 ht hX hs.syn hid he).symm

theorem listing2_accept_est {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c)
    (hX : Target2 c W X) (k : State → Stats2 → Stats2)
    (hkm : ∀ s st, st.bad ≤ (k s st).bad) {s : State} (hs : Agrees c.base W X s)
    (hk : ∀ s' st, s'.unf.length < s.unf.length → Agrees c.base W X s' → (k s' st).bad = 0 →
      inSpan c.base (fullMask c.base X) = true)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev)
    (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban) (st : Stats2) (T : List ℕ)
    (hTw : (T ++ w).Perm (X ev.id)) (hnd : T.Nodup) (hban : ∀ l ∈ T, ban.mem l = false)
    (hlen : T.length ≤ left)
    (hcl : ∀ e ∈ knownCells c.base s.unf ev.id,
      sig.getD e 0 = sigCell (c.base.tab ev.id) T e)
    (h : (listing2 c ev.id (knownCells c.base s.unf ev.id) (accept2 c W k s ev) Stats2.tick left
      sig w ban st).bad = 0) :
    inSpan c.base (fullMask c.base X) = true := by
  obtain ⟨hid, -, -⟩ := hs.ent ev hev.1
  have hTlt : ∀ l ∈ T, l < (c.base.tab ev.id).nQ := fun l hl =>
    hX.lt ev.id l (hTw.mem_iff.1 (List.mem_append_left w hl))
  have key := listing2_compl c ev.id hid ht.adj ht.base.cols ht.base.misc ht.acert ht.dict
    (knownCells c.base s.unf ev.id) (fun e he => (mem_knownCells.1 he).1)
    (accept2 c W k s ev) Stats2.tick
    (fun L a => L.Perm (X ev.id) → a.bad = 0 → inSpan c.base (fullMask c.base X) = true)
    (fun L L' a hp hw hp' hb => hw (hp.trans hp') hb)
    (fun L a hp hb => accept2_est ht hX k hs hk hev hp hb)
    (fun L L' a hw hp hb => hw hp (by
      have h1 := accept2_mono c W k hkm s ev L' a
      omega))
    (fun L a hw hp hb => hw hp hb)
    left sig w ban st T hnd hTlt hban hlen hcl
  exact key hTw h

theorem expand2_est {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X)
    (k : State → Stats2 → Stats2) (hkm : ∀ s st, st.bad ≤ (k s st).bad) {s : State}
    (hs : Agrees c.base W X s)
    (hk : ∀ s' st, s'.unf.length < s.unf.length → Agrees c.base W X s' → (k s' st).bad = 0 →
      inSpan c.base (fullMask c.base X) = true)
    {ev : UEnt} (hev : LeastAt s.unf (fun v => (X v).length) ev) {st : Stats2}
    (h : (expand2 c W k s ev st).bad = 0) : inSpan c.base (fullMask c.base X) = true := by
  obtain ⟨hid, -, hlo⟩ := hs.ent ev hev.1
  have hcap : (X ev.id).length ≤ capFor W s ev := le_capFor (feas_target hs hev)
  simp only [expand2] at h
  split at h
  · exfalso
    omega
  · refine listing2_accept_est ht hX k hkm hs hk hev _ _ [] _ st (X ev.id) (by simp) ?_ ?_ hcap
      ?_ h
    · exact nodup_of_sorted (hX.sorted ev.id)
    · intro l _
      show (decide (l < 0) || (c.base.tab ev.id).ban0.getD l false) = false
      rw [(misc_facts ht.base.misc hid).2 l]
      simp
    · intro e he
      rw [targetArr_getD c.base s ev.id (mem_knownCells.1 he).1, (mem_knownCells.1 he).2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact tgt_known2 ht hX hs.syn hid he

theorem search2_est {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X) :
    ∀ (d : ℕ) (s : State) (st : Stats2), s.unf.length ≤ d → Agrees c.base W X s →
      (search2 c W d s st).bad = 0 → inSpan c.base (fullMask c.base X) = true := by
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
    simp only [search2, hunf, List.isEmpty_nil, ↓reduceIte] at h
    exact leaf2_est hs hunf h
  | succ d ih =>
    intro s st hlen hs h
    by_cases hunf : s.unf = []
    · simp only [search2, hunf, List.isEmpty_nil, ↓reduceIte] at h
      exact leaf2_est hs hunf h
    · have hemp : s.unf.isEmpty = false := by
        cases hu : s.unf with
        | nil => exact absurd hu hunf
        | cons a r => rfl
      simp only [search2, hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ev, hev⟩ := exists_least (fun v => (X v).length) s.unf hunf
      obtain ⟨st', hst'⟩ := foldl_bad2 (fun ev st' => expand2 c W (search2 c W d) s ev st')
        (fun ev st' => expand2_mono c W _ (search2_mono c W d) s ev st') s.unf st.node h ev hev.1
      exact expand2_est ht hX (search2 c W d) (search2_mono c W d) hs
        (fun s' st'' hl hag hb => ih s' st'' (by omega) hag hb) hev hst'

/-! ### The root state -/

def rootEnt2 (c : Ctx2) (A : List ℕ) (v : ℕ) : UEnt :=
  { id := v
    lo := slFloor2 c (A.map fun v => ({ id := v, lo := 1, prio := 0 } : UEnt)) [] v
    prio := prioOf c.base (A.map fun v => ({ id := v, lo := 1, prio := 0 } : UEnt)) v }

theorem rootState2_unf (c : Ctx2) (A : List ℕ) :
    (rootState2 c A).unf = A.map (rootEnt2 c A) := by
  show ((A.map fun v => ({ id := v, lo := 1, prio := 0 } : UEnt)).map _) = _
  rw [List.map_map]
  rfl

theorem root_agrees2 {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X) :
    Agrees c.base W X (rootState2 c (activeOf c.base X)) := by
  have hunf := rootState2_unf c (activeOf c.base X)
  have hmem : ∀ eu ∈ (rootState2 c (activeOf c.base X)).unf,
      ∃ v ∈ activeOf c.base X, eu = rootEnt2 c (activeOf c.base X) v := by
    intro eu heu
    rw [hunf] at heu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 heu
    exact ⟨v, hv, rfl⟩
  have hsyn0 : ∀ unf : List UEnt, (∀ v, isUnf unf v = false → v ∉ activeOf c.base X) →
      ∀ v, v < c.base.NS → isUnf unf v = false → ∀ e, e < (c.base.tab v).E →
        (lookupSyn [] v).getD e 0 = sigCell (c.base.tab v) (X v) e := by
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
    show slFloor2 c _ [] v ≤ (X v).length
    apply slFloor2_le ht.adj ht.base.cols hv1 (nodup_of_sorted (hX.sorted v)) (hX.lt v) hpos
    intro e he
    apply tgt_known2 ht hX (hsyn0 _ ?_) hv1 he
    intro u hu hact
    have h1 := (isUnf_map_id (fun v => ({ id := v, lo := 1, prio := 0 } : UEnt))
      (fun _ => rfl)).2 hact
    rw [hu] at h1
    exact Bool.noConfusion h1
  · intro v hv hfix e he
    apply hsyn0 _ ?_ v hv hfix e he
    intro u hu hact
    have h1 := (isUnf_map_id (rootEnt2 c (activeOf c.base X)) (fun _ => rfl)).2 hact
    rw [← hunf, hu] at h1
    exact Bool.noConfusion h1
  · show 0 + sumW X (rootState2 c (activeOf c.base X)).unf ≤ W
    rw [hunf, sumW_map X _ (fun _ => rfl)]
    have h1 := sum_filter_le (fun v => (X v).length) (fun v => !(X v).isEmpty)
      (List.range c.base.NS)
    have h2 := hX.weight
    show 0 + ((List.filter (fun v => !(X v).isEmpty) (List.range c.base.NS)).map
      fun v => (X v).length).sum ≤ W
    omega
  · intro g
    show _ ↔ (Nat.testBit 0 g = true ∨
      ∃ eu ∈ (rootState2 c (activeOf c.base X)).unf, ∃ l ∈ X eu.id, (c.base.tab eu.id).q l = g)
    rw [Bridge.testBit_fullMask, Nat.zero_testBit]
    constructor
    · rintro ⟨v, hv, l, hl, hq⟩
      refine Or.inr ⟨rootEnt2 c (activeOf c.base X) v, ?_, l, hl, hq⟩
      rw [hunf]
      refine List.mem_map.2 ⟨v, mem_activeOf.2 ⟨hv, fun h => ?_⟩, rfl⟩
      rw [h] at hl
      exact absurd hl List.not_mem_nil
    · rintro (h | ⟨eu, heu, l, hl, hq⟩)
      · exact absurd h Bool.false_ne_true
      · obtain ⟨v, hv, rfl⟩ := hmem eu heu
        exact ⟨v, (mem_activeOf.1 hv).1, l, hl, hq⟩

/-! ### Mixed active sets: the root jobs -/

theorem mem_mixedJobs {c : Ctx2} {W : ℕ} {A : List ℕ} {ev : UEnt} {q p : ℕ}
    (hA : A ∈ subLists (List.range c.base.NS)) (hadm : mixedSet c.base A = true)
    (hev : ev ∈ (rootState2 c A).unf) (hcap : ¬ capFor W (rootState2 c A) ev < ev.lo)
    (hq : q ∈ rootQs c.base ev.id)
    (hp : p = 0 ∨ (¬ capFor W (rootState2 c A) ev < 2 ∧ p < (c.base.tab ev.id).nQ ∧ q < p)) :
    (⟨A, ev.id, q, p⟩ : Job) ∈ mixedJobs c W := by
  unfold mixedJobs
  rw [List.mem_flatMap]
  refine ⟨A, List.mem_filter.2 ⟨hA, hadm⟩, ?_⟩
  show _ ∈ (rootState2 c A).unf.flatMap _
  rw [List.mem_flatMap]
  refine ⟨ev, hev, ?_⟩
  show _ ∈ (if capFor W (rootState2 c A) ev < ev.lo then [] else _)
  rw [ite_eq_right hcap, List.mem_flatMap]
  refine ⟨q, hq, ?_⟩
  rcases hp with hp | ⟨h2, hpn, hqp⟩
  · rw [hp]
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [ite_eq_right h2, List.mem_filterMap]
    exact ⟨p, List.mem_range.2 hpn, by rw [ite_eq_left hqp]⟩

theorem runMixed_eq {c : Ctx2} {W : ℕ} {job : Job} {st : Stats2} {ev : UEnt}
    (hfind : (rootState2 c job.act).unf.find? (fun e => e.id == job.v) = some ev) :
    runMixed c W job st =
      if job.p = 0 then
        accept2 c W (search2 c W (rootState2 c job.act).unf.length) (rootState2 c job.act) ev
          [job.q] st
      else if capFor W (rootState2 c job.act) ev < 2 then st
      else
        listing2 c ev.id (knownCells c.base (rootState2 c job.act).unf ev.id)
          (accept2 c W (search2 c W (rootState2 c job.act).unf.length) (rootState2 c job.act) ev)
          Stats2.tick (capFor W (rootState2 c job.act) ev - 2)
          (xorSig (c.base.tab ev.id).E
            (xorSig (c.base.tab ev.id).E (targetArr c.base (rootState2 c job.act) ev.id)
              ((c.base.tab ev.id).col.getD job.q #[]))
            ((c.base.tab ev.id).col.getD job.p #[]))
          [job.p, job.q] ⟨job.p + 1, (c.base.tab ev.id).ban0⟩ st := by
  unfold runMixed
  simp only [hfind]

/-- The mixed jobs find a target whose active set is not a single slice. -/
theorem mixed_complete {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X)
    (hmix : mixedSet c.base (activeOf c.base X) = true)
    (hjobs : ∀ job ∈ mixedJobs c W, (runMixed c W job {}).bad = 0) :
    inSpan c.base (fullMask c.base X) = true := by
  have hs := root_agrees2 ht hX
  have hunf := rootState2_unf c (activeOf c.base X)
  have hAne : activeOf c.base X ≠ [] := by
    intro h
    rw [h] at hmix
    simp [mixedSet] at hmix
  have hune : (rootState2 c (activeOf c.base X)).unf ≠ [] := by
    rw [hunf]
    intro h
    exact hAne (List.map_eq_nil_iff.1 h)
  obtain ⟨ev, hev⟩ := exists_least (fun v => (X v).length) _ hune
  obtain ⟨hid, hpos, hlo⟩ := hs.ent ev hev.1
  have hcap : (X ev.id).length ≤ capFor W (rootState2 c (activeOf c.base X)) ev :=
    le_capFor (feas_target hs hev)
  have hevEq : ev = rootEnt2 c (activeOf c.base X) ev.id ∧ ev.id ∈ activeOf c.base X := by
    have h1 := hev.1
    rw [hunf] at h1
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
    exact ⟨rfl, hv⟩
  have hfind : (rootState2 c (activeOf c.base X)).unf.find? (fun e => e.id == ev.id) =
      some ev := by
    rw [hunf, find_map_id _ (fun _ => rfl) _ _ hevEq.2]
    exact congrArg some hevEq.1.symm
  have hsorted := hX.sorted ev.id
  have hk : ∀ s' st, s'.unf.length < (rootState2 c (activeOf c.base X)).unf.length →
      Agrees c.base W X s' →
      (search2 c W (rootState2 c (activeOf c.base X)).unf.length s' st).bad = 0 →
      inSpan c.base (fullMask c.base X) = true :=
    fun s' st hl hag hb => search2_est ht hX _ s' st (Nat.le_of_lt hl) hag hb
  have hncap : ¬ capFor W (rootState2 c (activeOf c.base X)) ev < ev.lo := by omega
  rcases hXe : X ev.id with _ | ⟨q, r⟩
  · rw [hXe] at hpos
    exact absurd hpos (Nat.not_succ_le_zero 0)
  · have hqlt : q < (c.base.tab ev.id).nQ :=
      hX.lt ev.id q (by rw [hXe]; exact List.mem_cons_self)
    have hq : q ∈ rootQs c.base ev.id := by
      unfold rootQs
      rw [List.mem_filter, List.mem_range]
      refine ⟨hqlt, ?_⟩
      cases hsh : c.base.shift with
      | false => rfl
      | true =>
        obtain ⟨q', r', h1, h2⟩ := hX.normal ev hev hsh
        rw [hXe] at h1
        have h3 : q = q' := (List.cons.inj h1).1
        rw [h3]
        simp [h2]
    rcases r with _ | ⟨p, r'⟩
    · have hjob := hjobs _ (mem_mixedJobs
        (show activeOf c.base X ∈ subLists (List.range c.base.NS) from filter_mem_subLists _ _)
        hmix hev.1 hncap hq (Or.inl rfl))
      rw [runMixed_eq hfind] at hjob
      simp only [↓reduceIte] at hjob
      exact accept2_est ht hX _ hs hk hev (by simp [hXe]) hjob
    · rw [hXe] at hsorted hcap
      obtain ⟨hq1, hs2⟩ := List.pairwise_cons.1 hsorted
      obtain ⟨hp1, hs3⟩ := List.pairwise_cons.1 hs2
      have hqp : q < p := hq1 p List.mem_cons_self
      have hplt : p < (c.base.tab ev.id).nQ := hX.lt ev.id p (by rw [hXe]; simp)
      simp only [List.length_cons] at hcap
      have hcap2 : ¬ capFor W (rootState2 c (activeOf c.base X)) ev < 2 := by omega
      have hjob := hjobs _ (mem_mixedJobs (p := p)
        (show activeOf c.base X ∈ subLists (List.range c.base.NS) from filter_mem_subLists _ _)
        hmix hev.1 hncap hq (Or.inr ⟨hcap2, hplt, hqp⟩))
      rw [runMixed_eq hfind] at hjob
      have hp0 : ¬ p = 0 := by omega
      simp only [hp0, hcap2, ↓reduceIte] at hjob
      refine listing2_accept_est ht hX _ (search2_mono c W _) hs hk hev _ _ [p, q] _ {} r' ?_ ?_
        ?_ ?_ ?_ hjob
      · rw [hXe]
        exact List.perm_append_comm.trans (List.Perm.swap q p r')
      · exact nodup_of_sorted hs3
      · intro l hl
        show (decide (l < p + 1) || (c.base.tab ev.id).ban0.getD l false) = false
        rw [(misc_facts ht.base.misc hid).2 l]
        have h1 := hp1 l hl
        simp
        omega
      · omega
      · intro e he
        have heE := (mem_knownCells.1 he).1
        rw [xorSig_getD _ _ _ heE, xorSig_getD _ _ _ heE, targetArr_getD c.base _ ev.id heE,
          (mem_knownCells.1 he).2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [tgt_known2 ht hX hs.syn hid he, hXe, sigCell_cons, sigCell_cons]
        exact xor_cancel3 _ _ _

/-! ### Single-slice active sets: the kernel walk -/

theorem solveK_zero (t : SliceTab) (k : KCert) : solveK t k (fun _ => 0) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bridge.bz_inj
  rw [solveK_bit, Nat.zero_testBit]
  have h : (k.cells.map fun e => ∑ b ∈ Finset.range (t.rowsAt e).size,
      Bridge.bz ((0 : ℕ).testBit b) * Bridge.bz (((k.dualT.getD e #[]).getD b 0).testBit x)) =
      k.cells.map fun _ => (0 : ZMod 2) := by
    apply List.map_congr_left
    intro e _
    apply Finset.sum_eq_zero
    intro b _
    rw [Nat.zero_testBit, bz_false, zero_mul]
  rw [h]
  simp [bz_false]

theorem gmask_testBit (t : SliceTab) (w g : ℕ) : ∀ (n a : ℕ),
    ((List.range n).foldl (fun a l => if w.testBit l then a ||| (1 <<< t.q l) else a) a).testBit g
        = true ↔
      (a.testBit g = true ∨ ∃ l, l < n ∧ w.testBit l = true ∧ t.q l = g) := by
  intro n
  induction n with
  | zero =>
    intro a
    simp
  | succ n ih =>
    intro a
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    constructor
    · intro h
      by_cases hw : w.testBit n = true
      · rw [ite_eq_left hw, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · rcases (ih a).1 h with h1 | ⟨l, hl, h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨l, by omega, h1, h2⟩
        · exact Or.inr ⟨n, by omega, hw, (Bridge.testBit_one_shiftLeft _ _).1 h⟩
      · rw [ite_eq_right hw] at h
        rcases (ih a).1 h with h1 | ⟨l, hl, h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨l, by omega, h1, h2⟩
    · intro h
      have hprev : (a.testBit g = true ∨ ∃ l, l < n ∧ w.testBit l = true ∧ t.q l = g) ∨
          (w.testBit n = true ∧ t.q n = g) := by
        rcases h with h | ⟨l, hl, h1, h2⟩
        · exact Or.inl (Or.inl h)
        · by_cases hln : l = n
          · rw [hln] at h1 h2
            exact Or.inr ⟨h1, h2⟩
          · exact Or.inl (Or.inr ⟨l, by omega, h1, h2⟩)
      rcases hprev with h1 | ⟨h1, h2⟩
      · by_cases hw : w.testBit n = true
        · rw [ite_eq_left hw, Nat.testBit_or, Bool.or_eq_true]
          exact Or.inl ((ih a).2 h1)
        · rw [ite_eq_right hw]
          exact (ih a).2 h1
      · rw [ite_eq_left h1, Nat.testBit_or, Bool.or_eq_true]
        exact Or.inr ((Bridge.testBit_one_shiftLeft _ _).2 h2)

theorem mem_le_sum (f : ℕ → ℕ) : ∀ (l : List ℕ) (v : ℕ), v ∈ l → f v ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    intro v hv
    exact absurd hv List.not_mem_nil
  | cons a r ih =>
    intro v hv
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hv with h | h
    · rw [h]
      omega
    · have := ih v h
      omega

theorem pureLeaf_mono (c : Ctx2) (W v w : ℕ) (st : Stats2) :
    st.bad ≤ (pureLeaf c W v w st).bad := by
  unfold pureLeaf
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · exact Nat.le_succ _

/-- The kernel walk finds a target that lies in a single slice. -/
theorem pure_complete {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c) (hX : Target2 c W X)
    {v : ℕ} (hact : activeOf c.base X = [v])
    (hjobs : ∀ j, j < (c.kernsAt v).length → (runPure c W v j {}).bad = 0) :
    inSpan c.base (fullMask c.base X) = true := by
  have hvA : v ∈ activeOf c.base X := by
    rw [hact]
    exact List.mem_cons_self
  obtain ⟨hv, hXv⟩ := mem_activeOf.1 hvA
  have hother : ∀ u, u < c.base.NS → u ≠ v → X u = [] := by
    intro u hu huv
    by_contra hne
    have h1 := mem_activeOf.2 ⟨hu, hne⟩
    rw [hact, List.mem_singleton] at h1
    exact huv h1
  -- the certificates of the slice
  have hk0 := Bridge.allR_iff.1 (by have := ht.kern; unfold chkKern at this; exact this) v hv
  obtain ⟨hk1, hk2⟩ := Bridge.and_true' hk0
  obtain ⟨hk3, hk4⟩ := Bridge.and_true' hk1
  have hnodup : ((c.kernsAt v).flatMap fun k => k.free).Nodup := of_decide_eq_true hk4
  have hne : c.kernsAt v ≠ [] := by
    intro h0
    rw [h0] at hk2
    simp at hk2
  have hnd := nodup_of_sorted (hX.sorted v)
  have hwt : (X v).length ≤ W := by
    have h2 := mem_le_sum (fun u => (X u).length) (List.range c.base.NS) v (List.mem_range.2 hv)
    have h3 := hX.weight
    omega
  -- one of the certificates has few of its free positions in the word
  have hsum := free_count_le (fun k : KCert => k.free) (c.kernsAt v) hnodup (X v)
  obtain ⟨k, hkmem, hkcnt⟩ := exists_le_div
    (fun k : KCert => (k.free.filter fun q => (maskOf (X v)).testBit q).length) (c.kernsAt v) W hne
    (Nat.le_trans hsum hwt)
  obtain ⟨hkc, hkcells⟩ := Bridge.and_true' (List.all_eq_true.1 hk3 k hkmem)
  have hkok := KOK.of_chk hkc
  have hcells : k.cells = List.range (c.base.tab v).E := beq_iff_eq.1 hkcells
  -- zero syndrome in every cell
  have hzero : ∀ e ∈ k.cells, (fun _ : ℕ => (0 : ℕ)) e =
      sigCell (c.base.tab v) (X v) e := by
    intro e he
    rw [hcells, List.mem_range] at he
    obtain ⟨hn, -, -, hne', -⟩ := Bridge.pair_facts ht.base.pair hv he
    rw [hX.cells v hv e he, hother _ hn hne', sigCell_nil]
  have hdec := kcert_decomp hkok (X v) hnd (hX.lt v) (fun _ => 0) hzero
  rw [solveK_zero, Nat.zero_and] at hdec
  -- the job of this certificate
  obtain ⟨j, hj, hjk⟩ := List.mem_iff_getElem.1 hkmem
  have hjob : (kenumB (pureLeaf c W v) k.basis (W / (c.kernsAt v).length) 0 {}).bad = 0 := by
    have h := hjobs j hj
    unfold runPure at h
    rw [List.getElem?_eq_getElem hj, hjk] at h
    exact h
  have hcount : selCount (fun i => (maskOf (X v)).testBit (k.free.getD i 0)) k.basis.length 0 ≤
      W / (c.kernsAt v).length := by
    have h1 : selCount (fun i => (maskOf (X v)).testBit (k.free.getD i 0)) k.free.length 0 =
        (k.free.filter fun q => (maskOf (X v)).testBit q).length :=
      selCount_free (fun q => (maskOf (X v)).testBit q) k.free []
    rw [hkok.len, h1]
    exact hkcnt
  -- the leaf of the target
  have hgoal : ∀ a : Stats2, (pureLeaf c W v (maskOf (X v)) a).bad = 0 →
      inSpan c.base (fullMask c.base X) = true := by
    intro a ha
    have hne0 : maskOf (X v) ≠ 0 := by
      intro h0
      cases hx : X v with
      | nil => exact hXv hx
      | cons q r =>
        have h1 := (Bridge.testBit_maskOf (X v) q).2 (by rw [hx]; exact List.mem_cons_self)
        rw [h0, Nat.zero_testBit] at h1
        exact Bool.noConfusion h1
    have hwt' : ¬ W < popcChunks 64 (maskOf (X v)) 0 := by
      have h1 := popcChunks_le 64 (maskOf (X v)) 0
      rw [card_bitSet_maskOf (X v) hnd] at h1
      omega
    have hg : gmask (c.base.tab v) (maskOf (X v)) = fullMask c.base X := by
      apply Nat.eq_of_testBit_eq
      intro g
      apply Bool.eq_iff_iff.2
      unfold gmask
      rw [gmask_testBit, Bridge.testBit_fullMask, Nat.zero_testBit]
      constructor
      · rintro (h1 | ⟨l, -, h1, h2⟩)
        · exact absurd h1 Bool.false_ne_true
        · exact ⟨v, hv, l, (Bridge.testBit_maskOf _ _).1 h1, h2⟩
      · rintro ⟨u, hu, l, hl, h2⟩
        by_cases huv : u = v
        · rw [huv] at hl h2
          exact Or.inr ⟨l, hX.lt v l hl, (Bridge.testBit_maskOf _ _).2 hl, h2⟩
        · rw [hother u hu huv] at hl
          exact absurd hl List.not_mem_nil
    unfold pureLeaf at ha
    rw [ite_eq_right hne0, ite_eq_right hwt', hg] at ha
    split at ha
    · assumption
    · exact absurd ha (Nat.succ_ne_zero _)
  exact kenumB_compl (pureLeaf c W v)
    (fun a : Stats2 => a.bad = 0 → inSpan c.base (fullMask c.base X) = true)
    (fun z a hw hb => hw (by
      have h1 := pureLeaf_mono c W v z a
      omega))
    (fun i => (maskOf (X v)).testBit (k.free.getD i 0))
    k.basis (W / (c.kernsAt v).length) 0 0 {} hcount
    (fun a => by
      rw [← hdec]
      exact hgoal a) hjob

/-! ### All jobs -/

/-- **Completeness of the search of generation 2.** -/
theorem search_complete2 {c : Ctx2} {W : ℕ} {X : ℕ → List ℕ} (ht : Tabs2 c)
    (hX : Target2 c W X) (hjobs : ∀ job ∈ jobsOf2 c W, (runJob2 c W job {}).bad = 0) :
    inSpan c.base (fullMask c.base X) = true := by
  have hadm := hX.adm
  unfold admissible at hadm
  rw [Bool.or_eq_true] at hadm
  by_cases hone : (activeOf c.base X).length = 1
  · obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 hone
    have hvA : v ∈ activeOf c.base X := by
      rw [hv]
      exact List.mem_cons_self
    apply pure_complete ht hX hv
    intro j hj
    apply hjobs (Job2.pure v j)
    unfold jobsOf2 pureJobs
    apply List.mem_append_right
    rw [List.mem_flatMap]
    exact ⟨v, List.mem_range.2 (mem_activeOf.1 hvA).1,
      List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩
  · have hmix : mixedSet c.base (activeOf c.base X) = true := by
      rcases hadm with h | h
      · exact absurd (beq_iff_eq.1 h) hone
      · exact h
    apply mixed_complete ht hX hmix
    intro job hjob
    exact hjobs (Job2.mixed job) (List.mem_append_left _ (List.mem_map.2 ⟨job, hjob, rfl⟩))

end QEDVerify.Check08v2
