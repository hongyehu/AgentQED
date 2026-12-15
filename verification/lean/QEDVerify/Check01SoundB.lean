/-
Soundness of `check01`, part 3b: the cycle search (`subB`, `rootB`).  If a configuration
`BadB` exists (a minimum logical with a decomposition into circuits and an anchored shortest
circuit), one of the cycle jobs returns `≥ BIG` (`jobsB_bad`).  The invariant followed is
I_B of the rule catalogue: the chosen qubits are the union of a subfamily `D' ⊆ D` that
contains the root circuit.
-/
import QEDVerify.Check01SoundA
import QEDVerify.Check01SoundB1

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QEDVerify.Check01

open Finset QEDVerify QEDVerify.Code01

/-! ### Marks -/

theorem isUsed_set (us : ByteArray) (x y : ℕ) (hx : x < us.size) :
    isUsed (us.set! x 1) y = (decide (y = x) || isUsed us y) := by
  obtain ⟨bs⟩ := us
  have hx' : x < bs.size := hx
  simp only [isUsed, ByteArray.get!, ByteArray.set!, Array.set!_eq_setIfInBounds,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : x = y
  · subst h; simp [hx']
  · have h' : ¬ y = x := fun e => h e.symm
    simp [h, h']

theorem size_set (us : ByteArray) (x : ℕ) (b : UInt8) : (us.set! x b).size = us.size := by
  obtain ⟨bs⟩ := us
  simp [ByteArray.set!, ByteArray.size]

theorem markAll_spec : ∀ (qs : List ℕ) (us : ByteArray), (∀ x ∈ qs, x < us.size) →
    (markAll us qs).size = us.size ∧
      ∀ y, isUsed (markAll us qs) y = true ↔ (y ∈ qs ∨ isUsed us y = true)
  | [], us, _ => ⟨rfl, fun y => by simp [markAll]⟩
  | x :: qs, us, h => by
    have hx := h x List.mem_cons_self
    have hsz : (us.set! x 1).size = us.size := size_set us x 1
    obtain ⟨h1, h2⟩ := markAll_spec qs (us.set! x 1) (fun z hz => by
      rw [hsz]; exact h z (List.mem_cons_of_mem _ hz))
    refine ⟨h1.trans hsz, fun y => ?_⟩
    have e : markAll us (x :: qs) = markAll (us.set! x 1) qs := rfl
    rw [e, h2 y, isUsed_set us x y hx, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    tauto

theorem isUsed_zero (n y : ℕ) : isUsed (ByteArray.mk (Array.replicate n 0)) y = false := by
  simp only [isUsed, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_replicate]
  by_cases h : y < n
  · simp [h]
  · simp [h]
    rfl

/-! ### The concrete state represents a set of edges -/

structure Rep (T : Tabs) (Tset : Finset (ℕ × ℕ)) (selQ : List ℕ) (us : ByteArray) : Prop where
  nodup : selQ.Nodup
  mem : ∀ x, x ∈ selQ ↔ x ∈ qset T Tset
  used : ∀ x, isUsed us x = true ↔ x ∈ selQ
  size : T.n ≤ us.size

theorem mem_qset {T : Tabs} {S : Finset (ℕ × ℕ)} {x : ℕ} :
    x ∈ qset T S ↔ ∃ e ∈ S, T.q e.1 e.2 = x := by
  unfold qset
  rw [Finset.mem_image]

theorem q_mem_qset {T : Tabs} (F : Facts T) {S : Finset (ℕ × ℕ)}
    (hv : ∀ e ∈ S, e.1 < 8 ∧ e.2 < T.P) {a p : ℕ} (ha : a < 8) (hp : p < T.P) :
    T.q a p ∈ qset T S ↔ (a, p) ∈ S := by
  rw [mem_qset]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨h1, h2⟩ := F.q_inj (hv e he).1 (hv e he).2 ha hp h
    have h3 : e = (a, p) := Prod.ext h1 h2
    rw [← h3]; exact he
  · intro h; exact ⟨(a, p), h, rfl⟩

theorem Rep.length {T : Tabs} (F : Facts T) {Tset : Finset (ℕ × ℕ)} {selQ : List ℕ}
    {us : ByteArray} (h : Rep T Tset selQ us) (hv : ∀ e ∈ Tset, e.1 < 8 ∧ e.2 < T.P) :
    selQ.length = Tset.card := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  have e : selQ.toFinset = qset T Tset := by
    ext x; rw [List.mem_toFinset, h.mem]
  rw [e]
  unfold qset
  apply Finset.card_image_of_injOn
  intro e₁ h₁ e₂ h₂ heq
  obtain ⟨h3, h4⟩ := F.q_inj (hv e₁ h₁).1 (hv e₁ h₁).2 (hv e₂ h₂).1 (hv e₂ h₂).2 heq
  exact Prod.ext h3 h4

theorem fibEven_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    {D' : Finset (Finset α)} (hdisj : (D' : Set (Finset α)).PairwiseDisjoint id)
    (h : ∀ X ∈ D', FibEven f X) : FibEven f (D'.biUnion id) := by
  intro y
  unfold fib
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · exact Finset.even_sum _ (fun X hX => h X hX y)
  · intro X hX Y hY hXY
    exact Finset.disjoint_filter_filter (hdisj hX hY hXY)

/-! ### The recursion -/

theorem subB_succ (T : Tabs) (W k fuel : ℕ) (selQ : List ℕ) (us : ByteArray) (ul : List ℕ) :
    subB T W k (fuel + 1) selQ us ul =
      if W - selQ.length < ul.length then 1
      else if ul.length = 0 then (if T.isStab selQ = true then 1 + CAND else BIG)
      else if W - selQ.length < k then 1
      else if BIG ≤ (if k ≤ ul.length then sumLt 8 (fun a => oneSlice T a selQ us ul) else 0)
        then (if k ≤ ul.length then sumLt 8 (fun a => oneSlice T a selQ us ul) else 0)
      else if W - selQ.length < 2 * k then
        1 + (if k ≤ ul.length then sumLt 8 (fun a => oneSlice T a selQ us ul) else 0)
      else match ul with
        | [] => BIG
        | p :: _ =>
          1 + (if k ≤ ul.length then sumLt 8 (fun a => oneSlice T a selQ us ul) else 0) +
            sumLt 8 fun a =>
              startB T a p k (min (W / 2) (W - selQ.length - k))
                ((W - selQ.length - ul.length) / 2) 0 us ul true fun cyc =>
                  if stabOK T (markAll us (cyc.map (T.q a))) (cyc.map (T.q a)) = true then
                    subB T W k fuel (cyc.map (T.q a) ++ selQ) (markAll us (cyc.map (T.q a)))
                      (cyc.reverse.foldl toggle ul)
                  else 0 := by
  rw [subB]
  rfl

/-- One closed cycle `C` (disjoint from the current set, inside the support) leads to a
state that again satisfies the invariant; the stabilizer test cannot reject it. -/
theorem closure_ge (T : Tabs) (F : Facts T) {W k fuel : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : MinSupp T W S) {D : Finset (Finset (ℕ × ℕ))} {C₀ : Finset (ℕ × ℕ)}
    (hIH : ∀ (D' : Finset (Finset (ℕ × ℕ))) (selQ : List ℕ) (us : ByteArray) (ul : List ℕ),
      D' ⊆ D → C₀ ∈ D' → Rep T (D'.biUnion id) selQ us → OddList Prod.snd (D'.biUnion id) ul →
      BIG ≤ subB T W k fuel selQ us ul)
    {Tset : Finset (ℕ × ℕ)} {selQ : List ℕ} {us : ByteArray} {ul : List ℕ}
    (hRep : Rep T Tset selQ us) (hul : OddList Prod.snd Tset ul) (hTS : Tset ⊆ S)
    {C : Finset (ℕ × ℕ)} {a : ℕ} (hCS : C ⊆ S) (hCa : ∀ e ∈ C, e.1 = a)
    (hdisj : Disjoint Tset C) {D'' : Finset (Finset (ℕ × ℕ))} (hD'' : D'' ⊆ D)
    (hC₀ : C₀ ∈ D'') (hbi : Tset ∪ C = D''.biUnion id) (cyc : List ℕ) (hnd : cyc.Nodup)
    (hmem : ∀ x, x ∈ cyc ↔ (a, x) ∈ C) :
    BIG ≤ (if stabOK T (markAll us (cyc.map (T.q a))) (cyc.map (T.q a)) = true then
        subB T W k fuel (cyc.map (T.q a) ++ selQ) (markAll us (cyc.map (T.q a)))
          (cyc.reverse.foldl toggle ul)
      else 0) := by
  have hvS := hS.valid
  have hvT : ∀ e ∈ Tset, e.1 < 8 ∧ e.2 < T.P := fun e he => hvS e (hTS he)
  have hcv : ∀ x ∈ cyc, a < 8 ∧ x < T.P := fun x hx => hvS _ (hCS ((hmem x).1 hx))
  have hqC : ∀ y, y ∈ cyc.map (T.q a) ↔ y ∈ qset T C := by
    intro y
    rw [List.mem_map, mem_qset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(a, x), (hmem x).1 hx, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have h1 : e = (a, e.2) := Prod.ext (hCa e he) rfl
      refine ⟨e.2, (hmem _).2 (by rw [← h1]; exact he), by rw [hCa e he]⟩
  have hqlt : ∀ y ∈ cyc.map (T.q a), y < us.size := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact lt_of_lt_of_le (F.q_lt a (hcv x hx).1 x (hcv x hx).2) hRep.size
  obtain ⟨hsz, hused'⟩ := markAll_spec (cyc.map (T.q a)) us hqlt
  have hqU : qset T (Tset ∪ C) = qset T Tset ∪ qset T C := by
    unfold qset; exact Finset.image_union _ _
  have hRep' : Rep T (Tset ∪ C) (cyc.map (T.q a) ++ selQ) (markAll us (cyc.map (T.q a))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, hRep.nodup, ?_⟩
      · apply hnd.map_on
        intro x hx y hy h
        exact (F.q_inj (hcv x hx).1 (hcv x hx).2 (hcv y hy).1 (hcv y hy).2 h).2
      · intro y hy z hz hyz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        rw [← hyz] at hz
        have h1 := (q_mem_qset F hvT (hcv x hx).1 (hcv x hx).2).1 ((hRep.mem _).1 hz)
        exact Finset.disjoint_left.1 hdisj h1 ((hmem x).1 hx)
    · intro x
      rw [List.mem_append, hqU, Finset.mem_union, hqC, hRep.mem, or_comm]
    · intro x
      rw [hused', List.mem_append, hRep.used]
    · rw [hsz]; exact hRep.size
  have hstab : stabOK T (markAll us (cyc.map (T.q a))) (cyc.map (T.q a)) = true := by
    unfold stabOK
    rw [List.all_eq_true]
    intro x _
    rw [List.all_eq_true]
    intro i _
    apply decide_eq_true
    refine le_trans (Nat.mul_le_mul_left 2 (List.countP_mono_left ?_)) (hS.half i)
    intro y _ hy
    apply decide_eq_true
    have h1 := (hRep'.mem y).1 ((hRep'.used y).1 hy)
    rw [mem_qset] at h1 ⊢
    obtain ⟨e, he, h2⟩ := h1
    exact ⟨e, Finset.union_subset hTS hCS he, h2⟩
  have hul' : OddList Prod.snd (Tset ∪ C) (cyc.reverse.foldl toggle ul) := by
    have hnd' : (cyc.reverse.map (Prod.mk a)).Nodup :=
      (List.nodup_reverse.2 hnd).map (fun x y h => (Prod.mk.inj h).2)
    have h1 := OddList.foldl (f := Prod.snd) (cyc.reverse.map (Prod.mk a)) hul hnd' (by
      intro e he heT
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact Finset.disjoint_left.1 hdisj heT ((hmem x).1 (List.mem_reverse.1 hx)))
    have h2 : (cyc.reverse.map (Prod.mk a)).toFinset = C := by
      ext e
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hmem x).1 (List.mem_reverse.1 hx)
      · intro he
        exact ⟨e.2, List.mem_reverse.2 ((hmem _).2 (by
          have h3 : e = (a, e.2) := Prod.ext (hCa e he) rfl
          rw [← h3]; exact he)), Prod.ext (hCa e he).symm rfl⟩
    have h3 : (cyc.reverse.map (Prod.mk a)).map Prod.snd = cyc.reverse := by
      rw [List.map_map]
      exact List.map_id _
    rw [h2, h3] at h1
    exact h1
  rw [if_pos hstab]
  rw [hbi] at hRep' hul'
  exact hIH D'' _ _ _ hD'' hC₀ hRep' hul'

theorem subB_ge (T : Tabs) (F : Facts T) {W : ℕ} {S : Finset (ℕ × ℕ)} (hS : MinSupp T W S)
    {D : Finset (Finset (ℕ × ℕ))} {C₀ : Finset (ℕ × ℕ)}
    (hdisj : (D : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id) (hDS : D.biUnion id = S)
    (hD : ∀ X ∈ D, IsSliceCircuit T.u T.v X ∧ (∃ a, ∀ e ∈ X, e.1 = a) ∧ 4 ≤ X.card ∧ Even X.card)
    (hC₀ : C₀ ∈ D) (hk : ∀ X ∈ D, C₀.card ≤ X.card) :
    ∀ (fuel : ℕ) (D' : Finset (Finset (ℕ × ℕ))) (selQ : List ℕ) (us : ByteArray) (ul : List ℕ),
      D' ⊆ D → C₀ ∈ D' → Rep T (D'.biUnion id) selQ us → OddList Prod.snd (D'.biUnion id) ul →
      BIG ≤ subB T W C₀.card fuel selQ us ul := by
  intro fuel
  induction fuel with
  | zero =>
    intro D' selQ us ul _ _ _ _
    rw [subB]
  | succ fuel ih =>
    intro D' selQ us ul hD' hC₀' hRep hul
    obtain ⟨Tset, hTdef⟩ : ∃ Tset, Tset = D'.biUnion id := ⟨_, rfl⟩
    rw [← hTdef] at hRep hul
    have hTS : Tset ⊆ S := by
      rw [hTdef, ← hDS]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hD'
    have hvT : ∀ e ∈ Tset, e.1 < 8 ∧ e.2 < T.P := fun e he => hS.valid e (hTS he)
    have hlen : selQ.length = Tset.card := hRep.length F hvT
    have hnu : ul.length = (oddPos Tset).card := hul.length
    have hSpos : PosEven (D.biUnion id) := by rw [hDS]; exact hS.pos
    have hSTc : (S \ Tset).card + Tset.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
    have hScard := hS.card
    have hdisj' : (D' : Set (Finset (ℕ × ℕ))).PairwiseDisjoint id :=
      hdisj.subset (Finset.coe_subset.2 hD')
    have hTu : FibEven (vtx T.u) Tset := by
      rw [hTdef]
      exact fibEven_biUnion _ hdisj'
        (fun X hX => ((isEvenSet_bipartite_iff _ _ _).1 (hD X (hD' hX)).1.2.1).1)
    have hTv : FibEven (vtx T.v) Tset := by
      rw [hTdef]
      exact fibEven_biUnion _ hdisj'
        (fun X hX => ((isEvenSet_bipartite_iff _ _ _).1 (hD X (hD' hX)).1.2.1).2)
    have hTne : Tset.Nonempty := by
      obtain ⟨e, he⟩ := (hD C₀ hC₀).1.1
      exact ⟨e, by rw [hTdef]; exact Finset.subset_biUnion_of_mem id hC₀' he⟩
    have hk4 : 4 ≤ C₀.card := (hD C₀ hC₀).2.2.1
    have h1 := card_oddPos_le_rem hS.pos hTS hS.card
    rw [subB_succ, if_neg (by omega)]
    by_cases hz : ul.length = 0
    · rw [if_pos hz]
      have hpos : PosEven Tset := hul.fibEven_of_length hz
      have heq := hS.minimal Tset hTS hTne hpos hTu hTv
      rw [hS.notStab selQ (fun x => by rw [hRep.mem, heq])]
      simp
    · rw [if_neg hz]
      have hneq : Tset ≠ S := by
        intro h
        have h2 : oddPos S = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro y hy
          exact (Nat.not_even_iff_odd.2 (mem_oddFib.1 hy)) (hS.pos y)
        rw [h, h2, Finset.card_empty] at hnu
        exact hz hnu
      have hres := shortest_le_card_residual hdisj hD' hk (by rw [← hTdef, hDS]; exact hneq)
      rw [hDS, ← hTdef] at hres
      rw [if_neg (by omega)]
      by_cases hone : ∃ a, ∀ e ∈ S \ Tset, e.1 = a
      · -- the residual lies in one slice: the one-slice test reports it
        obtain ⟨a, hone⟩ := hone
        obtain ⟨hSeq, hfree, hcardeq⟩ := one_slice_residual' hS.pos hTS hone
        have hRes := one_slice_residual hS.pos hTS hone
        obtain ⟨e₀, he₀⟩ : (S \ Tset).Nonempty := Finset.card_pos.1 (by omega)
        have ha8 : a < 8 := by
          rw [← hone e₀ he₀]; exact (hS.valid e₀ (Finset.mem_sdiff.1 he₀).1).1
        have hkn : C₀.card ≤ ul.length := by omega
        have hulS : ∀ p ∈ ul, (a, p) ∈ S ∧ (a, p) ∉ Tset := by
          intro p hp
          have hp' : p ∈ oddPos Tset := (hul.2 p).1 hp
          have h2 : (a, p) ∈ S \ Tset := by rw [hRes]; exact Finset.mem_image_of_mem _ hp'
          exact Finset.mem_sdiff.1 h2
        have hall : ul.all (fun p => !isUsed us (T.q a p)) = true := by
          rw [List.all_eq_true]
          intro p hp
          obtain ⟨h2, h3⟩ := hulS p hp
          have h4 : isUsed us (T.q a p) = false := by
            rw [Bool.eq_false_iff]
            intro h5
            exact h3 ((q_mem_qset F hvT ha8 (hS.valid _ h2).2).1 ((hRep.mem _).1 ((hRep.used _).1 h5)))
          rw [h4]; rfl
        have hulF : ul.toFinset = oddPos Tset := by
          ext y; rw [List.mem_toFinset, hul.2]
        have hRu : FibEven (vtx T.u) ((oddPos Tset).image (Prod.mk a)) := by
          rw [← hRes]; exact hS.hu.sdiff hTu hTS
        have hRv : FibEven (vtx T.v) ((oddPos Tset).image (Prod.mk a)) := by
          rw [← hRes]; exact hS.hv.sdiff hTv hTS
        have heven : evenTest T a ul = true := by
          unfold evenTest
          rw [List.all_eq_true]
          intro p _
          have e1 : (ul.countP fun p' => T.u a p' == T.u a p) = fib (T.u a) (oddPos Tset) (T.u a p) := by
            rw [countP_eq_card _ _ hul.1, hulF]
            unfold fib
            congr 1
          have e2 : (ul.countP fun p' => T.v a p' == T.v a p) = fib (T.v a) (oddPos Tset) (T.v a p) := by
            rw [countP_eq_card _ _ hul.1, hulF]
            unfold fib
            congr 1
          have h2 := hRu (a, T.u a p)
          have h3 := hRv (a, T.v a p)
          rw [fib_vtx_image, if_pos rfl] at h2 h3
          rw [e1, e2, Nat.even_iff.1 h2, Nat.even_iff.1 h3]
          rfl
        have hstab : T.isStab (ul.map (T.q a) ++ selQ) = false := by
          apply hS.notStab
          intro x
          rw [List.mem_append, hRep.mem, List.mem_map]
          conv_rhs => rw [hSeq]
          unfold qset
          rw [Finset.image_union, Finset.mem_union, Finset.image_image, or_comm]
          apply or_congr Iff.rfl
          rw [Finset.mem_image]
          constructor
          · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hul.2 p).1 hp, rfl⟩
          · rintro ⟨p, hp, rfl⟩; exact ⟨p, (hul.2 p).2 hp, rfl⟩
        have hbig : BIG ≤ oneSlice T a selQ us ul := by
          unfold oneSlice
          rw [if_pos (by rw [hall, heven]; rfl), hstab]
          simp
        have hc1 : BIG ≤ (if C₀.card ≤ ul.length then
            sumLt 8 (fun a => oneSlice T a selQ us ul) else 0) := by
          rw [if_pos hkn]; exact sumLt_ge ha8 hbig
        rw [if_pos hc1]; exact hc1
      · by_cases hc1 : BIG ≤ (if C₀.card ≤ ul.length then
            sumLt 8 (fun a => oneSlice T a selQ us ul) else 0)
        · rw [if_pos hc1]; exact hc1
        · rw [if_neg hc1]
          obtain ⟨p, ul', rfl⟩ : ∃ p ul', ul = p :: ul' := by
            cases ul with
            | nil => exact absurd rfl hz
            | cons p ul' => exact ⟨p, ul', rfl⟩
          have hp : p ∈ oddPos Tset := (hul.2 p).1 List.mem_cons_self
          obtain ⟨a, C, hC, hCD', haC, haT, hTC, hbi, hD''⟩ :=
            exists_next_cycle hdisj hD' hSpos (by rw [← hTdef]; exact hp)
          rw [← hTdef] at haT hTC hbi
          obtain ⟨hCcirc, ⟨a', hCa'⟩, _, _⟩ := hD C hC
          have haa : a' = a := (hCa' _ haC).symm
          subst haa
          have hCS : C ⊆ S := by rw [← hDS]; exact Finset.subset_biUnion_of_mem id hC
          have ha8 : a' < 8 := (hS.valid _ (hCS haC)).1
          have hns := card_part_le_of_not_one_slice hdisj hD' (fun X hX => (hD X hX).2.1) hk
            (by rw [hDS, ← hTdef]; exact hone) hC hCD'
          rw [hDS, ← hTdef] at hns
          rw [if_neg (by omega)]
          refine le_trans ?_ (Nat.le_add_left _ _)
          apply sumLt_ge ha8
          apply startB_ge T F C hCcirc ha8 hCa' (fun e he => (hS.valid e (hCS he)).2) haC
            (hk C hC)
          · have h2 := card_le_half_of_one_slice hS.pos hCS hCa' hS.card
            exact Nat.le_min.2 ⟨h2, by omega⟩
          · intro e he
            rw [Bool.eq_false_iff]
            intro h5
            have h6 := (q_mem_qset F hvT ha8 (hS.valid e (hCS he)).2).1
              ((hRep.mem _).1 ((hRep.used _).1 h5))
            have h7 : e = (a', e.2) := Prod.ext (hCa' e he) rfl
            rw [← h7] at h6
            exact Finset.disjoint_left.1 hTC h6 he
          · exact fun e _ => Nat.zero_le _
          · have h2 := fresh_budget_rem hS.pos hTS hCS hTC (injOn_snd_of_one_slice hCa') hS.card
            have h3 : (C.filter fun e => e.2 ∉ p :: ul') = C.filter fun e => e.2 ∉ oddPos Tset := by
              apply Finset.filter_congr
              intro e _
              rw [hul.2]
            rw [h3]
            omega
          · intro cyc hnd hmem
            exact closure_ge T F hS ih hRep hul hTS hCS hCa' hTC hD''
              (Finset.mem_insert_of_mem hC₀') hbi cyc hnd hmem

/-! ### From `BadB` to a job -/

theorem jobsB_bad (T : Tabs) (F : Facts T) (W : ℕ) (S : Finset (ℕ × ℕ)) (h : BadB T W S) :
    ∃ j < numJobsT T W, BIG ≤ runJob T W j := by
  obtain ⟨hS, D, C₀, a₀, p₀, hdisj, hDS, hD, hC₀, hk, hk3, hap, hpmin, hanch⟩ := h
  obtain ⟨hcirc, ⟨a', ha'⟩, h4, heven⟩ := hD C₀ hC₀
  have haa : a' = a₀ := (ha' _ hap).symm
  subst haa
  have hCS : C₀ ⊆ S := by rw [← hDS]; exact Finset.subset_biUnion_of_mem id hC₀
  obtain ⟨ha8, hpP⟩ := hS.valid _ (hCS hap)
  -- the root job
  have hroot : BIG ≤ rootB T W a' p₀ C₀.card := by
    unfold rootB
    apply startB_ge T F C₀ hcirc ha8 ha' (fun e he => (hS.valid e (hCS he)).2) hap (le_refl _)
      (le_refl _) (fun e _ => isUsed_zero _ _) hpmin (Finset.card_filter_le _ _)
    intro cyc hnd hmem
    have hRep0 : Rep T ∅ [] (ByteArray.mk (Array.replicate T.n 0)) := by
      refine ⟨List.nodup_nil, fun x => by simp [qset], fun x => by simp [isUsed_zero], ?_⟩
      show T.n ≤ (Array.replicate T.n (0 : UInt8)).size
      simp
    have h1 := closure_ge T F hS (subB_ge T F hS hdisj hDS hD hC₀ hk (W + 2)) hRep0
      (OddList.nil Prod.snd) (Finset.empty_subset S) hCS ha' (Finset.disjoint_empty_left _)
      (Finset.singleton_subset_iff.2 hC₀) (Finset.mem_singleton_self C₀) (by simp) cyc hnd hmem
    rw [List.append_nil] at h1
    exact h1
  obtain ⟨r, hr, hrp⟩ := exists_root F hpP hanch
  obtain ⟨R, hR⟩ : ∃ R, R = 64 * T.step := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = numK W := ⟨_, rfl⟩
  rw [← hR] at hr
  obtain ⟨c, hc⟩ := heven
  have hK' : K = (W / 3 - 2) / 2 := hK
  obtain ⟨i, hi⟩ : ∃ i, i = (C₀.card - 4) / 2 := ⟨_, rfl⟩
  have hik : 2 * i + 4 = C₀.card := by omega
  have hiK : i < K := by omega
  have hRpos : 0 < R := by omega
  have hKpos : 0 < K := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = R * a' + r := ⟨_, rfl⟩
  have hm8 : m + 1 ≤ 8 * R := by
    have : R * a' ≤ R * 7 := Nat.mul_le_mul_left R (by omega)
    omega
  have hmK := Nat.mul_le_mul_right K hm8
  rw [Nat.add_mul, Nat.one_mul] at hmK
  have e1 : (K * m + i) / K = m := by
    rw [Nat.mul_add_div hKpos, Nat.div_eq_of_lt hiK, Nat.add_zero]
  have e2 : (K * m + i) % K = i := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hiK]
  have e3 : m / R = a' := by
    rw [hm, Nat.mul_add_div hRpos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have e4 : m % R = r := by
    rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have e5 : K * m = m * K := Nat.mul_comm _ _
  refine ⟨28 * R + (K * m + i), ?_, ?_⟩
  · unfold numJobsT
    rw [← hR, ← hK]
    omega
  · unfold runJob
    simp only [← hR, ← hK]
    rw [if_neg (by omega), Nat.add_sub_cancel_left, e1, e2, e3, e4, hrp, hik]
    exact hroot

end QEDVerify.Check01
