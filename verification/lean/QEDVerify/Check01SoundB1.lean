/-
Soundness of `check01`, part 3a: the enumeration of the simple cycles through an edge
(`pathB`, `startB`).  If `C` is a circuit of the slice graph `G_a` through the edge `(a, p)`
that satisfies the length window, the floor, the fresh-edge budget and uses no marked qubit,
and the continuation returns `≥ BIG` on the list of positions of `C`, then `startB` returns
`≥ BIG` (`startB_ge`): neither the distance bound nor the weighted-cost bound cuts `C`.
-/
import QEDVerify.Check01SoundBase

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QEDVerify.Check01

open Finset QEDVerify QEDVerify.Code01

/-- Vertices of the union of the slice graphs: `inl (a, x)` a U-vertex, `inr (a, y)` a
V-vertex of slice `a`. -/
abbrev Vtx := (ℕ × ℕ) ⊕ (ℕ × ℕ)

def eU (T : Tabs) (e : ℕ × ℕ) : Vtx := Sum.inl (vtx T.u e)
def eV (T : Tabs) (e : ℕ × ℕ) : Vtx := Sum.inr (vtx T.v e)

/-- The number the checker uses for a vertex. -/
def vid : Vtx → ℕ := Sum.elim Prod.snd Prod.snd

def VtxOK (T : Tabs) (a : ℕ) (z : Vtx) : Prop :=
  (∃ q < T.P, z = Sum.inl (a, T.u a q)) ∨ (∃ q < T.P, z = Sum.inr (a, T.v a q))

def EdgeOK (T : Tabs) (a floor orig : ℕ) (us : ByteArray) (e : ℕ × ℕ) : Prop :=
  e.1 = a ∧ e.2 < T.P ∧ floor ≤ e.2 ∧ e.2 ≠ orig ∧ isUsed us (T.q a e.2) = false

/-- Number of steps of a walk at positions outside `odd`. -/
def freshCnt (odd : List ℕ) (l : List ((ℕ × ℕ) × Vtx)) : ℕ := l.countP fun s => !mem s.1.2 odd

theorem freshCnt_cons (odd : List ℕ) (s : (ℕ × ℕ) × Vtx) (l : List ((ℕ × ℕ) × Vtx)) :
    freshCnt odd (s :: l) = (if mem s.1.2 odd then 0 else 1) + freshCnt odd l := by
  unfold freshCnt
  rw [List.countP_cons]
  by_cases h : mem s.1.2 odd = true
  · simp [h]
  · have h' : mem s.1.2 odd = false := by simpa using h
    simp [h']
    omega

theorem vid_lt {T : Tabs} (F : Facts T) {a : ℕ} (ha : a < 8) {z : Vtx} (hz : VtxOK T a z) :
    vid z < T.VV := by
  rcases hz with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have := F.u_lt a ha q hq
    have := F.hVV
    show T.u a q < T.VV
    omega
  · exact F.v_lt a ha q hq

theorem vid_inj {T : Tabs} (F : Facts T) {a : ℕ} (ha : a < 8) {z z' : Vtx} (hz : VtxOK T a z)
    (hz' : VtxOK T a z') (h : vid z = vid z') : z = z' := by
  rcases hz with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> rcases hz' with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
  · have h' : T.u a q = T.u a q' := h
    rw [h']
  · have h' : T.u a q = T.v a q' := h
    have := F.u_lt a ha q hq
    have := F.v_ge a ha q' hq'
    omega
  · have h' : T.v a q = T.u a q' := h
    have := F.u_lt a ha q' hq'
    have := F.v_ge a ha q hq
    omega
  · have h' : T.v a q = T.v a q' := h
    rw [h']

theorem join_cases {T : Tabs} {a q : ℕ} {x y : Vtx} (h : Joins (eV T) (eU T) (a, q) x y) :
    (x = Sum.inr (a, T.v a q) ∧ y = Sum.inl (a, T.u a q)) ∨
      (x = Sum.inl (a, T.u a q) ∧ y = Sum.inr (a, T.v a q)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem walk_end_mem {T : Tabs} {x z : Vtx} {l : List ((ℕ × ℕ) × Vtx)}
    (hw : IsWalk (eV T) (eU T) x l z) : l ≠ [] → z ∈ l.map Prod.snd := by
  induction hw with
  | nil x => intro h; exact absurd rfl h
  | @cons x y z p l hj hw' ih =>
    intro _
    rw [List.map_cons]
    by_cases hl : l = []
    · subst hl
      cases hw'
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hl)

theorem walk_vtxOK {T : Tabs} {a : ℕ} {x z : Vtx} {l : List ((ℕ × ℕ) × Vtx)}
    (hw : IsWalk (eV T) (eU T) x l z) :
    (∀ s ∈ l, s.1.1 = a ∧ s.1.2 < T.P) → ∀ s ∈ l, VtxOK T a s.2 := by
  induction hw with
  | nil x => intro _ s hs; simp at hs
  | @cons x y z p l hj hw' ih =>
    intro hE s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · obtain ⟨h1, h2⟩ := hE (p, y) List.mem_cons_self
      obtain ⟨a', q⟩ := p
      have h1' : a' = a := h1
      subst h1'
      rcases join_cases hj with ⟨_, h4⟩ | ⟨_, h4⟩
      · exact Or.inl ⟨q, h2, h4⟩
      · exact Or.inr ⟨q, h2, h4⟩
    · exact ih (fun s' hs' => hE s' (List.mem_cons_of_mem _ hs')) s hs

/-- C1-R23 for the checked table: a walk to the target has at least `dist` edges. -/
theorem hops_le {T : Tabs} (F : Facts T) {a tgt : ℕ} (ha : a < 8) (htgt : tgt < T.VV)
    {x z : Vtx} {l : List ((ℕ × ℕ) × Vtx)} (hw : IsWalk (eV T) (eU T) x l z) :
    vid z = tgt → (∀ s ∈ l, s.1.1 = a ∧ s.1.2 < T.P) → T.dist a tgt (vid x) ≤ l.length := by
  induction hw with
  | nil x =>
    intro hz _
    rw [hz, F.dist0 a ha tgt htgt]
    exact Nat.zero_le _
  | @cons x y z p l hj hw' ih =>
    intro hz hE
    have h3 := ih hz (fun s' hs' => hE s' (List.mem_cons_of_mem _ hs'))
    obtain ⟨h1, h2⟩ := hE (p, y) List.mem_cons_self
    obtain ⟨a', q⟩ := p
    have h1' : a' = a := h1
    subst h1'
    have hL := F.distL a' ha tgt htgt q h2
    rw [List.length_cons]
    rcases join_cases hj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx]; rw [hy] at h3
      have e1 : vid (Sum.inr (a', T.v a' q)) = T.v a' q := rfl
      have e2 : vid (Sum.inl (a', T.u a' q)) = T.u a' q := rfl
      rw [e1]; rw [e2] at h3
      omega
    · rw [hx]; rw [hy] at h3
      have e1 : vid (Sum.inr (a', T.v a' q)) = T.v a' q := rfl
      have e2 : vid (Sum.inl (a', T.u a' q)) = T.u a' q := rfl
      rw [e2]; rw [e1] at h3
      omega

/-- C1-R24 for a table accepted by `costOK`: the cost of a vertex is at most the number of
fresh edges on any admissible walk from it to the target. -/
theorem cost_valid {T : Tabs} (F : Facts T) {a tgt floor orig : ℕ} (ha : a < 8)
    (htgt : tgt < T.VV) {us : ByteArray} {odd Z : List ℕ} {c : Array ℕ}
    (hZ : ∀ q, q ∈ odd → isUsed us (T.q a q) = false → q ≠ orig → q ∈ Z)
    (hc : costOK T a tgt Z c = true) {xz z : Vtx} {l : List ((ℕ × ℕ) × Vtx)}
    (hw : IsWalk (eV T) (eU T) xz l z) (hz : vid z = tgt) (hx : VtxOK T a xz)
    (hE : ∀ s ∈ l, EdgeOK T a floor orig us s.1) : getElem! c (vid xz) ≤ freshCnt odd l := by
  unfold costOK at hc
  rw [Bool.and_eq_true, allLt_iff, List.all_eq_true] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hc1' : ∀ w < T.VV, getElem! c (w) ≤ T.dist a tgt w := fun w hw => of_decide_eq_true (hc1 w hw)
  have hc2' : ∀ q ∈ Z, getElem! c (T.u a q) = getElem! c (T.v a q) ∧ ∀ w < T.VV,
      getElem! c (w) ≤ getElem! c (T.u a q) + T.dist a (T.u a q) w ∧ getElem! c (w) ≤ getElem! c (T.v a q) + T.dist a (T.v a q) w := by
    intro q hq
    have h1 := hc2 q hq
    rw [Bool.and_eq_true, allLt_iff] at h1
    refine ⟨beq_iff_eq.1 h1.1, fun w hw => ?_⟩
    have h2 := h1.2 w hw
    rw [Bool.and_eq_true] at h2
    exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2⟩
  have key : ∀ {x y : Vtx} {l : List ((ℕ × ℕ) × Vtx)}, IsWalk (eV T) (eU T) x l y →
      VtxOK T a x → (∀ s ∈ l, EdgeOK T a floor orig us s.1) →
      (∀ w < T.VV, getElem! c (w) ≤ T.dist a (vid y) w) → ∀ w r, w < T.VV →
      (∀ s < T.VV, T.dist a s w ≤ T.dist a s (vid x) + r) → getElem! c (w) ≤ r + freshCnt odd l := by
    intro x y l hw
    induction hw with
    | nil x =>
      intro hx _ hy w r hw hwr
      have h1 := hy w hw
      have h2 := hwr (vid x) (vid_lt F ha hx)
      rw [F.dist0 a ha _ (vid_lt F ha hx)] at h2
      omega
    | @cons x y' y p l hj hw' ih =>
      intro hx hE hy w r hw hwr
      obtain ⟨h1, h2, _, h4, h5⟩ := hE (p, y') List.mem_cons_self
      obtain ⟨a', q⟩ := p
      have h1' : a' = a := h1
      subst h1'
      have hE' : ∀ s ∈ l, EdgeOK T a' floor orig us s.1 :=
        fun s' hs' => hE s' (List.mem_cons_of_mem _ hs')
      have hy'ok : VtxOK T a' y' := by
        rcases join_cases hj with ⟨_, h6⟩ | ⟨_, h6⟩
        · exact Or.inl ⟨q, h2, h6⟩
        · exact Or.inr ⟨q, h2, h6⟩
      have hxy : ∀ s < T.VV, T.dist a' s (vid x) ≤ T.dist a' s (vid y') + 1 := by
        intro s hs
        have hL := F.distL a' ha s hs q h2
        rcases join_cases hj with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · rw [h6, h7]; exact hL.2
        · rw [h6, h7]; exact hL.1
      rw [freshCnt_cons]
      by_cases hq : mem q odd = true
      · have hqZ : q ∈ Z := hZ q ((mem_iff q odd).1 hq) h5 h4
        obtain ⟨heq, hrel⟩ := hc2' q hqZ
        have hxc : getElem! c (w) ≤ getElem! c (vid x) + T.dist a' (vid x) w ∧ getElem! c (vid x) = getElem! c (vid y') := by
          rcases join_cases hj with ⟨h6, h7⟩ | ⟨h6, h7⟩
          · rw [h6, h7]; exact ⟨(hrel w hw).2, heq.symm⟩
          · rw [h6, h7]; exact ⟨(hrel w hw).1, heq⟩
        have h8 := ih hy'ok hE' hy (vid y') 0 (vid_lt F ha hy'ok) (fun s _ => Nat.le_refl _)
        have h9 := hwr (vid x) (vid_lt F ha hx)
        rw [F.dist0 a' ha _ (vid_lt F ha hx)] at h9
        have h10 : (if mem (((a', q), y') : (ℕ × ℕ) × Vtx).1.2 odd = true then 0 else 1) = 0 :=
          if_pos hq
        rw [h10]
        omega
      · have h8 := ih hy'ok hE' hy w (r + 1) hw (fun s hs => by
          have := hwr s hs
          have := hxy s hs
          omega)
        have h10 : (if mem (((a', q), y') : (ℕ × ℕ) × Vtx).1.2 odd = true then 0 else 1) = 1 :=
          if_neg hq
        rw [h10]
        omega
  have h := key hw hx hE (fun w hw' => by rw [hz]; exact hc1' w hw') (vid xz) 0 (vid_lt F ha hx)
    (fun s _ => Nat.le_refl _)
  omega

/-! ### The path recursion -/

def costCut (cost : Option (Array ℕ)) (fresh x : ℕ) : Bool :=
  match cost with
  | some c => decide (fresh < getElem! c (x))
  | none => false

def edgeStep (T : Tabs) (a tgt orig floor minLen : ℕ) (us : ByteArray) (odd : List ℕ)
    (cont : List ℕ → ℕ) (rec : ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ) (d x len fresh : ℕ)
    (path vis : List ℕ) (q : ℕ) : ℕ :=
  if (decide (q < floor) || q == orig || isUsed us (T.q a q)) = true then 0
  else if fresh < (if mem q odd = true then 0 else 1) then 0
  else if (T.u a q + T.v a q - x == tgt) = true then
    (if len + 1 < minLen then 0 else cont (q :: path))
  else if (d != 0 && !mem (T.u a q + T.v a q - x) vis) = true then
    rec (T.u a q + T.v a q - x) (len + 1) (fresh - (if mem q odd = true then 0 else 1))
      (q :: path) ((T.u a q + T.v a q - x) :: vis)
  else 0

theorem pathB_succ (T : Tabs) (a tgt orig floor minLen : ℕ) (us : ByteArray) (odd : List ℕ)
    (cost : Option (Array ℕ)) (cont : List ℕ → ℕ) (d x len fresh : ℕ) (path vis : List ℕ) :
    pathB T a tgt orig floor minLen us odd cost cont (d + 1) x len fresh path vis =
      if d + 1 < T.dist a tgt x then 1
      else if costCut cost fresh x = true then 1
      else 1 + sumLt 8 fun i =>
        edgeStep T a tgt orig floor minLen us odd cont
          (pathB T a tgt orig floor minLen us odd cost cont d) d x len fresh path vis
          (T.incAt a x i) := by
  rw [pathB.eq_def]
  rfl

theorem pathB_ge (T : Tabs) (F : Facts T) {a p floor minLen : ℕ} {us : ByteArray}
    {odd : List ℕ} {cost : Option (Array ℕ)} {cont : List ℕ → ℕ} (ha : a < 8) (hp : p < T.P)
    (hcost : ∀ c, cost = some c → ∀ (xz : Vtx) (l : List ((ℕ × ℕ) × Vtx)),
      IsWalk (eV T) (eU T) xz l (Sum.inl (a, T.u a p)) → VtxOK T a xz →
      (∀ s ∈ l, EdgeOK T a floor p us s.1) → getElem! c (vid xz) ≤ freshCnt odd l) :
    ∀ (rest : List ((ℕ × ℕ) × Vtx)) (xz : Vtx) (d len fresh : ℕ) (path vis : List ℕ),
      IsWalk (eV T) (eU T) xz rest (Sum.inl (a, T.u a p)) → rest ≠ [] →
      (xz :: rest.map Prod.snd).Nodup → VtxOK T a xz →
      (∀ s ∈ rest, EdgeOK T a floor p us s.1) → (∀ s ∈ rest, VtxOK T a s.2) →
      (∀ s ∈ rest, s.2 ≠ Sum.inl (a, T.u a p) → vid s.2 ∉ vis) →
      rest.length ≤ d → minLen ≤ len + rest.length → freshCnt odd rest ≤ fresh →
      BIG ≤ cont ((rest.map fun s => s.1.2).reverse ++ path) →
      BIG ≤ pathB T a (T.u a p) p floor minLen us odd cost cont d (vid xz) len fresh path vis := by
  have htgt : T.u a p < T.VV := by
    have := F.u_lt a ha p hp
    have := F.hVV
    omega
  have htok : VtxOK T a (Sum.inl (a, T.u a p)) := Or.inl ⟨p, hp, rfl⟩
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons s rest' ih =>
    intro xz d len fresh path vis hw _ hnd hx hE hV hvis hd hlen hfr hcont
    obtain ⟨e, y⟩ := s
    have hEv : ∀ s ∈ (e, y) :: rest', s.1.1 = a ∧ s.1.2 < T.P :=
      fun s hs => ⟨(hE s hs).1, (hE s hs).2.1⟩
    have hhops := hops_le F ha htgt hw rfl hEv
    have hcst : ¬ costCut cost fresh (vid xz) = true := by
      unfold costCut
      cases hc : cost with
      | none => simp
      | some c =>
        have := hcost c hc xz _ hw hx hE
        simp only [decide_eq_true_eq]
        omega
    obtain ⟨he1, heP, hefl, heo, heu⟩ := hE (e, y) List.mem_cons_self
    obtain ⟨a', q⟩ := e
    have he1' : a' = a := he1
    subst he1'
    have hyok : VtxOK T a' y := hV _ List.mem_cons_self
    rw [List.length_cons] at hd hlen hhops
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [List.map_cons, List.nodup_cons, List.nodup_cons] at hnd
    obtain ⟨hxn, hyn, hnd'⟩ := hnd
    cases hw with
    | cons hj hw' =>
      have hjc := join_cases hj
      have hinc : ∃ i < 8, T.incAt a' (vid xz) i = q := by
        rcases hjc with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact F.inc_v a' ha q heP
        · rw [h1]; exact F.inc_u a' ha q heP
      have hnxt : T.u a' q + T.v a' q - vid xz = vid y := by
        rcases hjc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          show T.u a' q + T.v a' q - T.v a' q = T.u a' q
          omega
        · rw [h1, h2]
          show T.u a' q + T.v a' q - T.u a' q = T.v a' q
          omega
      obtain ⟨i, hi, hinc⟩ := hinc
      rw [pathB_succ, if_neg (by omega), if_neg hcst]
      refine le_trans ?_ (Nat.le_add_left _ _)
      apply sumLt_ge hi
      show BIG ≤ edgeStep T a' (T.u a' p) p floor minLen us odd cont _ d' (vid xz) len fresh path
        vis (T.incAt a' (vid xz) i)
      rw [hinc]
      unfold edgeStep
      rw [hnxt]
      have hb1 : (decide (q < floor) || q == p || isUsed us (T.q a' q)) = false := by
        rw [decide_eq_false (Nat.not_lt.2 hefl), heu, beq_eq_false_iff_ne.2 heo]
        rfl
      rw [if_neg (by rw [hb1]; exact Bool.false_ne_true)]
      have hfc := freshCnt_cons odd ((a', q), y) rest'
      have hfc' : freshCnt odd (((a', q), y) :: rest') =
          (if mem q odd = true then 0 else 1) + freshCnt odd rest' := hfc
      rw [hfc'] at hfr
      rw [if_neg (by omega)]
      by_cases hy : y = Sum.inl (a', T.u a' p)
      · have hvy : (vid y == T.u a' p) = true := by rw [hy]; exact beq_self_eq_true _
        rw [if_pos hvy]
        have hr : rest' = [] := by
          by_contra hne
          have := walk_end_mem hw' hne
          rw [← hy] at this
          exact hyn this
        subst hr
        rw [List.length_nil] at hlen
        rw [if_neg (by omega)]
        simpa using hcont
      · have hvy : ¬ (vid y == T.u a' p) = true := by
          intro h
          exact hy (vid_inj F ha hyok htok (beq_iff_eq.1 h))
        rw [if_neg hvy]
        have hr : rest' ≠ [] := by
          intro hr
          subst hr
          cases hw'
          exact hy rfl
        have hlen' : 0 < rest'.length := List.length_pos_of_ne_nil hr
        have hvis1 : vid y ∉ vis := hvis _ List.mem_cons_self hy
        have hb2 : (d' != 0 && !mem (vid y) vis) = true := by
          have h1 : (d' != 0) = true := by simpa using (by omega : d' ≠ 0)
          have h2 : mem (vid y) vis = false := by
            rw [Bool.eq_false_iff]
            exact fun h => hvis1 ((mem_iff _ _).1 h)
          rw [h1, h2]; rfl
        rw [if_pos hb2]
        apply ih y d' (len + 1) _ (q :: path) (vid y :: vis) hw' hr
          (List.nodup_cons.2 ⟨hyn, hnd'⟩) hyok
          (fun s hs => hE s (List.mem_cons_of_mem _ hs))
          (fun s hs => hV s (List.mem_cons_of_mem _ hs))
        · intro s hs hst hmem
          rcases List.mem_cons.1 hmem with h1 | h1
          · have h2 := vid_inj F ha (hV s (List.mem_cons_of_mem _ hs)) hyok h1
            have h3 : s.2 ∈ rest'.map Prod.snd := List.mem_map_of_mem hs
            rw [h2] at h3
            exact hyn h3
          · exact hvis s (List.mem_cons_of_mem _ hs) hst h1
        · omega
        · omega
        · omega
        · have e1 : ((((a', q), y) :: rest').map fun s => s.1.2).reverse ++ path =
              (rest'.map fun s => s.1.2).reverse ++ q :: path := by
            simp
          rw [← e1]
          exact hcont

/-! ### From a circuit to `startB` -/

theorem edgeBd_swap {Vt P : Type*} [DecidableEq Vt] (e₁ e₂ : P → Vt) :
    edgeBd e₁ e₂ = edgeBd e₂ e₁ := by
  funext p
  unfold edgeBd
  exact add_comm _ _

theorem IsCircuit.swap {Vt P : Type*} [DecidableEq Vt] [DecidableEq P] {e₁ e₂ : P → Vt}
    {C : Finset P} (h : IsCircuit e₁ e₂ C) : IsCircuit e₂ e₁ C := by
  unfold IsCircuit IsEvenSet at *
  rw [edgeBd_swap e₂ e₁]
  exact h

theorem countP_eq_card {β : Type*} [DecidableEq β] (m : List β) (P : β → Bool)
    (hnd : m.Nodup) : m.countP P = (m.toFinset.filter fun x => P x = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_filter,
    List.toFinset_card_of_nodup (hnd.filter _)]

def costOf (T : Tabs) (a p fresh : ℕ) (us : ByteArray) (odd : List ℕ) (useCost : Bool) :
    Option (Array ℕ) :=
  if (useCost && decide (3 ≤ fresh)) = true then
    if costOK T a (T.u a p) (odd.filter fun p' => !isUsed us (T.q a p') && p' != p)
        (calcCost T a (T.u a p) (odd.filter fun p' => !isUsed us (T.q a p') && p' != p)) = true
    then some (calcCost T a (T.u a p) (odd.filter fun p' => !isUsed us (T.q a p') && p' != p))
    else none
  else none

theorem startB_eq (T : Tabs) (a p lo hi fresh floor : ℕ) (us : ByteArray) (odd : List ℕ)
    (useCost : Bool) (cont : List ℕ → ℕ) :
    startB T a p lo hi fresh floor us odd useCost cont =
      if (decide (hi < lo) || isUsed us (T.q a p)) = true then 0
      else pathB T a (T.u a p) p floor lo us odd (costOf T a p fresh us odd useCost) cont (hi - 1)
        (T.v a p) 1 (fresh - (if mem p odd = true then 0 else 1)) [p] [T.v a p] := rfl

/-- **Completeness of the cycle enumeration.**  `C` a circuit of the slice graphs inside
slice `a` through `(a, p)`, of length in `[lo, hi]`, with unmarked qubits, positions `≥ floor`
and at most `fresh` positions outside `odd`.  If `cont` returns `≥ BIG` on every list of the
positions of `C`, so does `startB`. -/
theorem startB_ge (T : Tabs) (F : Facts T) {a p lo hi fresh floor : ℕ} {us : ByteArray}
    {odd : List ℕ} {useCost : Bool} {cont : List ℕ → ℕ} (C : Finset (ℕ × ℕ))
    (hC : IsSliceCircuit T.u T.v C) (ha : a < 8) (hCa : ∀ e ∈ C, e.1 = a)
    (hCP : ∀ e ∈ C, e.2 < T.P) (hp : (a, p) ∈ C) (hlo : lo ≤ C.card) (hhi : C.card ≤ hi)
    (hunused : ∀ e ∈ C, isUsed us (T.q a e.2) = false) (hfloor : ∀ e ∈ C, floor ≤ e.2)
    (hfresh : (C.filter fun e => e.2 ∉ odd).card ≤ fresh)
    (hcont : ∀ cyc : List ℕ, cyc.Nodup → (∀ x, x ∈ cyc ↔ (a, x) ∈ C) → BIG ≤ cont cyc) :
    BIG ≤ startB T a p lo hi fresh floor us odd useCost cont := by
  have hpP : p < T.P := hCP _ hp
  have hsw : IsCircuit (eV T) (eU T) C := IsCircuit.swap hC
  obtain ⟨l, hw, hvnd, hend, hE⟩ := hsw.exists_path hp
  have hlen : l.length + 1 = C.card := by
    have h1 := List.toFinset_card_of_nodup hend
    rw [hE, Finset.card_erase_of_mem hp, List.length_map] at h1
    have h2 := Finset.card_pos.2 ⟨_, hp⟩
    omega
  have hmemE : ∀ s ∈ l, s.1 ∈ C ∧ s.1 ≠ (a, p) := by
    intro s hs
    have h1 : s.1 ∈ (l.map Prod.fst).toFinset := List.mem_toFinset.2 (List.mem_map_of_mem hs)
    rw [hE] at h1
    exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1⟩
  have hEdge : ∀ s ∈ l, EdgeOK T a floor p us s.1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmemE s hs
    refine ⟨hCa _ h1, hCP _ h1, hfloor _ h1, fun h3 => h2 (Prod.ext (hCa _ h1) h3), hunused _ h1⟩
  have hEv : ∀ s ∈ l, s.1.1 = a ∧ s.1.2 < T.P := fun s hs => ⟨(hEdge s hs).1, (hEdge s hs).2.1⟩
  have hx0 : VtxOK T a (eV T (a, p)) := Or.inr ⟨p, hpP, rfl⟩
  have hVok := walk_vtxOK hw hEv
  have hne : l ≠ [] := by
    intro h
    subst h
    cases hw
  rw [startB_eq]
  have hc0 : (decide (hi < lo) || isUsed us (T.q a p)) = false := by
    rw [decide_eq_false (by omega), hunused _ hp]
    rfl
  rw [if_neg (by rw [hc0]; exact Bool.false_ne_true)]
  rw [List.nodup_cons] at hvnd
  -- the fresh edges of `C`
  have hfr : (if mem p odd = true then 0 else 1) + freshCnt odd l ≤ fresh := by
    have h1 : freshCnt odd l = ((C.erase (a, p)).filter fun e => e.2 ∉ odd).card := by
      unfold freshCnt
      have h2 : l.countP (fun s => !mem s.1.2 odd)
          = (l.map Prod.fst).countP (fun e => !mem e.2 odd) := by
        rw [List.countP_map]; rfl
      rw [h2, countP_eq_card _ _ hend, hE]
      congr 1
      apply Finset.filter_congr
      intro e _
      rw [Bool.not_eq_true', ← Bool.not_eq_true, mem_iff]
    have h3 : (C.filter fun e => e.2 ∉ odd).card =
        (if mem p odd = true then 0 else 1) + ((C.erase (a, p)).filter fun e => e.2 ∉ odd).card := by
      conv_lhs => rw [← Finset.insert_erase hp]
      rw [Finset.filter_insert]
      by_cases hm : mem p odd = true
      · rw [if_neg (fun h : (a, p).2 ∉ odd => h ((mem_iff p odd).1 hm)), if_pos hm, Nat.zero_add]
      · rw [if_pos (fun h : (a, p).2 ∈ odd => hm ((mem_iff p odd).2 h)), if_neg hm,
          Finset.card_insert_of_notMem (fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_filter _ h))]
        omega
    omega
  apply pathB_ge T F ha hpP ?_ l (eV T (a, p)) (hi - 1) 1 _ [p] [T.v a p] hw hne
    (List.nodup_cons.2 hvnd) hx0 hEdge hVok
  · intro s hs _ hmem
    rw [List.mem_singleton] at hmem
    have h1 : s.2 = eV T (a, p) := vid_inj F ha (hVok s hs) hx0 hmem
    have h3 : s.2 ∈ l.map Prod.snd := List.mem_map_of_mem hs
    rw [h1] at h3
    exact hvnd.1 h3
  · omega
  · omega
  · omega
  · apply hcont
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.2 ?_, List.nodup_singleton p, ?_⟩
      · have h1 : (l.map fun s => s.1.2) = (l.map Prod.fst).map Prod.snd := by
          rw [List.map_map]; rfl
        rw [h1]
        apply hend.map_on
        intro e he e' he' h2
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
        obtain ⟨s', hs', rfl⟩ := List.mem_map.1 he'
        exact Prod.ext ((hEv s hs).1.trans (hEv s' hs').1.symm) h2
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        rw [List.mem_reverse, List.mem_map] at hx
        obtain ⟨s, hs, rfl⟩ := hx
        rw [hy]
        exact (hEdge s hs).2.2.2.1
    · intro x
      rw [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton]
      constructor
      · rintro (⟨s, hs, rfl⟩ | rfl)
        · have h1 := (hmemE s hs).1
          have h2 : s.1 = (a, s.1.2) := Prod.ext (hCa _ h1) rfl
          rw [← h2]; exact h1
        · exact hp
      · intro hx
        by_cases hxp : x = p
        · exact Or.inr hxp
        · left
          have h1 : (a, x) ∈ (l.map Prod.fst).toFinset := by
            rw [hE]
            exact Finset.mem_erase.2 ⟨fun h => hxp (Prod.mk.inj h).2, hx⟩
          obtain ⟨s, hs, h2⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
          exact ⟨s, hs, by rw [h2]⟩
  · -- the cost table
    intro c hc xz l' hw' hxz hE'
    unfold costOf at hc
    by_cases h1 : (useCost && decide (3 ≤ fresh)) = true
    · rw [if_pos h1] at hc
      by_cases h2 : costOK T a (T.u a p) (odd.filter fun p' => !isUsed us (T.q a p') && p' != p)
          (calcCost T a (T.u a p) (odd.filter fun p' => !isUsed us (T.q a p') && p' != p)) = true
      · rw [if_pos h2] at hc
        injection hc with hc
        rw [← hc]
        have htgt : T.u a p < T.VV := by
          have := F.u_lt a ha p hpP
          have := F.hVV
          omega
        refine cost_valid F ha htgt ?_ h2 hw' rfl hxz hE'
        intro q hq hqu hqp
        rw [List.mem_filter]
        refine ⟨hq, ?_⟩
        rw [hqu, bne_iff_ne.2 hqp]
        rfl
      · rw [if_neg h2] at hc
        exact absurd hc (by simp)
    · rw [if_neg h1] at hc
      exact absurd hc (by simp)

end QEDVerify.Check01
