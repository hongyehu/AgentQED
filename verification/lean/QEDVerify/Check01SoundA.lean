/-
Soundness of `check01`, part 2: the two-slice search.  If a configuration `BadA` exists (a
minimum logical on exactly two slices with anchored least position), one of the two-slice
jobs returns `≥ BIG` (`jobsA_bad`).
-/
import QEDVerify.Check01SoundBase

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QEDVerify.Check01

open Finset QEDVerify QEDVerify.Code01

/-! ### Supports of the form `{a} × X` -/

theorem fib_vtx_image (u : ℕ → ℕ → ℕ) (X : Finset ℕ) (a : ℕ) (z : ℕ × ℕ) :
    fib (vtx u) (X.image (Prod.mk a)) z = if z.1 = a then fib (u a) X z.2 else 0 := by
  unfold fib
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
  by_cases h : z.1 = a
  · rw [if_pos h]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h1; exact congrArg Prod.snd h1
    · intro h1; exact Prod.ext h.symm h1
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h1
    exact h (congrArg Prod.fst h1).symm

theorem fib_snd_image (X : Finset ℕ) (a p : ℕ) :
    fib Prod.snd (X.image (Prod.mk a)) p = (X.filter fun x => x = p).card := by
  unfold fib
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]

theorem image_mk_disjoint (X Y : Finset ℕ) {a b : ℕ} (hab : a ≠ b) :
    Disjoint (X.image (Prod.mk a)) (Y.image (Prod.mk b)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨y, _, h⟩ := Finset.mem_image.1 h2
  exact hab (congrArg Prod.fst h).symm

/-! ### The search -/

/-- The four vertex classes of a pair of slices `a`, `b`. -/
def clsA (T : Tabs) (a b k p : ℕ) : ℕ :=
  if k = 0 then T.u a p else if k = 1 then T.v a p else if k = 2 then T.u b p else T.v b p

theorem clsA_ge3 (T : Tabs) (a b k : ℕ) (hk : 3 ≤ k) : clsA T a b k = clsA T a b 3 := by
  funext p
  unfold clsA
  rw [if_neg (by omega : ¬ k = 0), if_neg (by omega : ¬ k = 1), if_neg (by omega : ¬ k = 2)]
  rfl

theorem recA_succ (T : Tabs) (a b floor fuel rem : ℕ) (sel forb o0 o1 o2 o3 : List ℕ) :
    recA T a b floor (fuel + 1) rem sel forb o0 o1 o2 o3 =
      if rem < max (max o0.length o1.length) (max o2.length o3.length) then 1
      else if max (max o0.length o1.length) (max o2.length o3.length) = 0 then
        if T.isStab (sel.flatMap fun p => [T.q a p, T.q b p]) then 1 + CAND else BIG
      else if (candsA T a b floor rem sel forb o0 o1 o2 o3).any List.isEmpty then 1
      else match pickMin (candsA T a b floor rem sel forb o0 o1 o2 o3) with
        | none => BIG
        | some opts => 1 + childrenA (fun o fb =>
            recA T a b floor fuel (rem - 1) (o :: sel) fb (toggle o0 (T.u a o))
              (toggle o1 (T.v a o)) (toggle o2 (T.u b o)) (toggle o3 (T.v b o))) opts forb := by
  rw [recA]
  rfl

theorem pickMin_mem : ∀ {cs : List (List ℕ)} {o : List ℕ}, pickMin cs = some o → o ∈ cs
  | [], o, h => by simp [pickMin] at h
  | c :: cs, o, h => by
    rw [pickMin] at h
    cases hp : pickMin cs with
    | none =>
      rw [hp] at h
      injection h with h
      rw [← h]; exact List.mem_cons_self
    | some d =>
      rw [hp] at h
      by_cases hd : d.length < c.length
      · have h' : some d = some o := by simpa [hd] using h
        injection h' with h'
        rw [← h']; exact List.mem_cons_of_mem _ (pickMin_mem hp)
      · have h' : some c = some o := by simpa [hd] using h
        injection h' with h'
        rw [← h']; exact List.mem_cons_self

theorem first_in (Γ : Finset ℕ) : ∀ (opts : List ℕ), (∃ p ∈ opts, p ∈ Γ) →
    ∃ before o after, opts = before ++ o :: after ∧ o ∈ Γ ∧ ∀ x ∈ before, x ∉ Γ
  | [], h => by obtain ⟨p, hp, _⟩ := h; simp at hp
  | a :: t, h => by
    by_cases ha : a ∈ Γ
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have ht : ∃ p ∈ t, p ∈ Γ := by
        obtain ⟨p, hp, hpΓ⟩ := h
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact absurd hpΓ ha
        · exact ⟨p, hp', hpΓ⟩
      obtain ⟨b, o, af, hsplit, ho, hb⟩ := first_in Γ t ht
      refine ⟨a :: b, o, af, by rw [hsplit]; rfl, ho, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha
      · exact hb x hx'

theorem childrenA_cons (rec : ℕ → List ℕ → ℕ) (o : ℕ) (rest forb : List ℕ) :
    childrenA rec (o :: rest) forb =
      if BIG ≤ rec o forb then rec o forb else rec o forb + childrenA rec rest (o :: forb) := rfl

theorem childrenA_ge (rec : ℕ → List ℕ → ℕ) : ∀ (before : List ℕ) (o : ℕ) (after forb : List ℕ),
    (∀ forb', (∀ x, x ∈ forb' ↔ x ∈ before ∨ x ∈ forb) → BIG ≤ rec o forb') →
    BIG ≤ childrenA rec (before ++ o :: after) forb
  | [], o, after, forb, h => by
    have h1 := h forb (fun x => by simp)
    rw [List.nil_append, childrenA_cons, if_pos h1]
    exact h1
  | b :: bs, o, after, forb, h => by
    rw [List.cons_append, childrenA_cons]
    by_cases hb : BIG ≤ rec b forb
    · rw [if_pos hb]; exact hb
    · rw [if_neg hb]
      have := childrenA_ge rec bs o after (b :: forb) (fun forb' hf => h forb' (fun x => by
        rw [hf x]; simp only [List.mem_cons]; tauto))
      omega

theorem OddList.fibEven_of_length {α : Type*} [DecidableEq α] {f : α → ℕ} {T : Finset α}
    {l : List ℕ} (h : OddList f T l) (hl : l.length = 0) : FibEven f T := by
  apply fibEven_of_oddFib_empty
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  have h1 := (h.2 y).2 hy
  rw [List.eq_nil_of_length_eq_zero hl] at h1
  simp at h1

theorem OddList.single {α : Type*} [DecidableEq α] (f : α → ℕ) (e : α) :
    OddList f ({e} : Finset α) [f e] := by
  have h := (OddList.nil f).insert (Finset.notMem_empty e)
  rw [show toggle [] (f e) = [f e] from rfl] at h
  simpa using h

section Search

variable (T : Tabs) (F : Facts T) {a b p₀ : ℕ} (ha : a < 8) (hb : b < 8) {Γ : Finset ℕ}
  (hΓP : ∀ p ∈ Γ, p < T.P) (hΓ : ∀ k, FibEven (clsA T a b k) Γ) (hp₀ : ∀ p ∈ Γ, p₀ ≤ p)

include F ha hb hΓP hΓ hp₀

/-- Every option list of an odd vertex contains a position of `Γ`, and no selected one. -/
theorem optsA_spec {rem : ℕ} {sel forb o0 o1 o2 o3 : List ℕ} (hsel : ∀ p ∈ sel, p ∈ Γ)
    (hnd : sel.Nodup) (hforb : ∀ p ∈ forb, p ∉ Γ) (hcard : Γ.card ≤ sel.length + rem)
    (h0 : OddList (clsA T a b 0) sel.toFinset o0) (h1 : OddList (clsA T a b 1) sel.toFinset o1)
    (h2 : OddList (clsA T a b 2) sel.toFinset o2) (h3 : OddList (clsA T a b 3) sel.toFinset o3)
    (k : ℕ) (hk : k < 4) {x : ℕ} (hx : x ∈ oddFib (clsA T a b k) sel.toFinset) :
    (∃ p ∈ optsA T a b p₀ rem sel forb o0 o1 o2 o3 k x, p ∈ Γ) ∧
      ∀ o ∈ optsA T a b p₀ rem sel forb o0 o1 o2 o3 k x, o ∉ sel := by
  have hT : sel.toFinset ⊆ Γ := fun p hp => hsel p (List.mem_toFinset.1 hp)
  have hrem : Γ.card ≤ sel.toFinset.card + rem := by
    rw [List.toFinset_card_of_nodup hnd]; exact hcard
  constructor
  · obtain ⟨p, hpΓ, hpT, hcp⟩ := exists_of_mem_oddFib (hΓ k) hT hx
    have hpP := hΓP p hpΓ
    have hpsel : p ∉ sel := fun h => hpT (List.mem_toFinset.2 h)
    have hpforb : p ∉ forb := fun h => hforb p h hpΓ
    have tight : ∀ (j : ℕ) (oj : List ℕ), OddList (clsA T a b j) sel.toFinset oj →
        (oj.length != rem || oj.contains (clsA T a b j p)) = true := by
      intro j oj hj
      by_cases hl : oj.length = rem
      · have h4 := tight_class (clsA T a b j) (hΓ j) hT hrem (by rw [← hj.length, hl]) hpΓ hpT
        rw [contains_true ((hj.2 _).2 h4)]
        exact Bool.or_true _
      · have h4 : (oj.length != rem) = true := by simpa using hl
        rw [h4]; rfl
    have hinc : p ∈ (List.range 8).map (T.incAt (if k < 2 then a else b) x) := by
      rw [List.mem_map]
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · obtain ⟨i, hi, hinc⟩ := F.inc_u a ha p hpP
        have hcp' : T.u a p = x := hcp
        exact ⟨i, List.mem_range.2 hi, by rw [← hcp']; exact hinc⟩
      · obtain ⟨i, hi, hinc⟩ := F.inc_v a ha p hpP
        have hcp' : T.v a p = x := hcp
        exact ⟨i, List.mem_range.2 hi, by rw [← hcp']; exact hinc⟩
      · obtain ⟨i, hi, hinc⟩ := F.inc_u b hb p hpP
        have hcp' : T.u b p = x := hcp
        exact ⟨i, List.mem_range.2 hi, by rw [← hcp']; exact hinc⟩
      · obtain ⟨i, hi, hinc⟩ := F.inc_v b hb p hpP
        have hcp' : T.v b p = x := hcp
        exact ⟨i, List.mem_range.2 hi, by rw [← hcp']; exact hinc⟩
    refine ⟨p, ?_, hpΓ⟩
    unfold optsA
    rw [List.mem_filter]
    refine ⟨hinc, ?_⟩
    show (decide (p₀ ≤ p) && !sel.contains p && !forb.contains p &&
      (o0.length != rem || o0.contains (T.u a p)) && (o1.length != rem || o1.contains (T.v a p)) &&
      (o2.length != rem || o2.contains (T.u b p)) && (o3.length != rem || o3.contains (T.v b p)))
      = true
    rw [decide_eq_true (hp₀ p hpΓ), contains_false hpsel, contains_false hpforb,
      show (o0.length != rem || o0.contains (T.u a p)) = true from tight 0 o0 h0,
      show (o1.length != rem || o1.contains (T.v a p)) = true from tight 1 o1 h1,
      show (o2.length != rem || o2.contains (T.u b p)) = true from tight 2 o2 h2,
      show (o3.length != rem || o3.contains (T.v b p)) = true from tight 3 o3 h3]
    rfl
  · intro o ho hmem
    unfold optsA at ho
    have h4 := (List.mem_filter.1 ho).2
    rw [contains_true hmem] at h4
    simp at h4

/-- The two-slice recursion cannot return below `BIG` while its state is consistent with a
position set `Γ` that is even in all four classes, minimal, and not a stabilizer. -/
theorem recA_ge
    (hmin : ∀ X, X ⊆ Γ → X.Nonempty → (∀ k, FibEven (clsA T a b k) X) → X = Γ)
    (hnot : ∀ sel : List ℕ, (∀ p, p ∈ sel ↔ p ∈ Γ) →
      T.isStab (sel.flatMap fun p => [T.q a p, T.q b p]) = false) :
    ∀ (fuel rem : ℕ) (sel forb o0 o1 o2 o3 : List ℕ), sel.Nodup → sel ≠ [] →
      (∀ p ∈ sel, p ∈ Γ) → (∀ p ∈ forb, p ∉ Γ) → Γ.card ≤ sel.length + rem →
      OddList (clsA T a b 0) sel.toFinset o0 → OddList (clsA T a b 1) sel.toFinset o1 →
      OddList (clsA T a b 2) sel.toFinset o2 → OddList (clsA T a b 3) sel.toFinset o3 →
      BIG ≤ recA T a b p₀ fuel rem sel forb o0 o1 o2 o3 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem sel forb o0 o1 o2 o3 _ _ _ _ _ _ _ _ _
    rw [recA]
  | succ fuel ih =>
    intro rem sel forb o0 o1 o2 o3 hnd hne hsel hforb hcard h0 h1 h2 h3
    rw [recA_succ]
    have hT : sel.toFinset ⊆ Γ := fun p hp => hsel p (List.mem_toFinset.1 hp)
    have hTc : sel.toFinset.card = sel.length := List.toFinset_card_of_nodup hnd
    have hrem : Γ.card ≤ sel.toFinset.card + rem := by rw [hTc]; exact hcard
    have hc0 := class_count_le (clsA T a b 0) (hΓ 0) hT hrem
    have hc1 := class_count_le (clsA T a b 1) (hΓ 1) hT hrem
    have hc2 := class_count_le (clsA T a b 2) (hΓ 2) hT hrem
    have hc3 := class_count_le (clsA T a b 3) (hΓ 3) hT hrem
    rw [← h0.length] at hc0
    rw [← h1.length] at hc1
    rw [← h2.length] at hc2
    rw [← h3.length] at hc3
    have hm : ¬ rem < max (max o0.length o1.length) (max o2.length o3.length) := by omega
    rw [if_neg hm]
    by_cases hz : max (max o0.length o1.length) (max o2.length o3.length) = 0
    · rw [if_pos hz]
      have hall : ∀ k, FibEven (clsA T a b k) sel.toFinset := by
        intro k
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
        rcases hk with rfl | rfl | rfl | hk
        · exact h0.fibEven_of_length (by omega)
        · exact h1.fibEven_of_length (by omega)
        · exact h2.fibEven_of_length (by omega)
        · rw [clsA_ge3 T a b k hk]; exact h3.fibEven_of_length (by omega)
      have hne' : sel.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil sel hne
        exact ⟨x, List.mem_toFinset.2 hx⟩
      have heq := hmin sel.toFinset hT hne' hall
      rw [hnot sel (fun p => by rw [← heq, List.mem_toFinset])]
      simp
    · rw [if_neg hz]
      have key : ∀ c ∈ candsA T a b p₀ rem sel forb o0 o1 o2 o3,
          (∃ p ∈ c, p ∈ Γ) ∧ ∀ o ∈ c, o ∉ sel := by
        intro c hc
        unfold candsA at hc
        obtain ⟨p, _, hc⟩ := List.mem_flatMap.1 hc
        simp only [List.mem_append] at hc
        rcases hc with ((hc | hc) | hc) | hc
        · by_cases hcon : o0.contains (T.u a p) = true
          · rw [if_pos hcon, List.mem_singleton] at hc
            rw [hc]
            exact optsA_spec T F ha hb hΓP hΓ hp₀ hsel hnd hforb hcard h0 h1 h2 h3 0 (by omega)
              ((h0.2 _).1 (List.contains_iff_mem.1 hcon))
          · rw [if_neg hcon] at hc; simp at hc
        · by_cases hcon : o1.contains (T.v a p) = true
          · rw [if_pos hcon, List.mem_singleton] at hc
            rw [hc]
            exact optsA_spec T F ha hb hΓP hΓ hp₀ hsel hnd hforb hcard h0 h1 h2 h3 1 (by omega)
              ((h1.2 _).1 (List.contains_iff_mem.1 hcon))
          · rw [if_neg hcon] at hc; simp at hc
        · by_cases hcon : o2.contains (T.u b p) = true
          · rw [if_pos hcon, List.mem_singleton] at hc
            rw [hc]
            exact optsA_spec T F ha hb hΓP hΓ hp₀ hsel hnd hforb hcard h0 h1 h2 h3 2 (by omega)
              ((h2.2 _).1 (List.contains_iff_mem.1 hcon))
          · rw [if_neg hcon] at hc; simp at hc
        · by_cases hcon : o3.contains (T.v b p) = true
          · rw [if_pos hcon, List.mem_singleton] at hc
            rw [hc]
            exact optsA_spec T F ha hb hΓP hΓ hp₀ hsel hnd hforb hcard h0 h1 h2 h3 3 (by omega)
              ((h3.2 _).1 (List.contains_iff_mem.1 hcon))
          · rw [if_neg hcon] at hc; simp at hc
      have hany : ¬ (candsA T a b p₀ rem sel forb o0 o1 o2 o3).any List.isEmpty = true := by
        intro hany
        obtain ⟨c, hc, hce⟩ := List.any_eq_true.1 hany
        obtain ⟨⟨p, hp, _⟩, _⟩ := key c hc
        rw [List.isEmpty_iff] at hce
        rw [hce] at hp
        simp at hp
      rw [if_neg hany]
      cases hpm : pickMin (candsA T a b p₀ rem sel forb o0 o1 o2 o3) with
      | none => exact le_refl _
      | some opts =>
        obtain ⟨⟨p, hpo, hpΓ⟩, hosel⟩ := key opts (pickMin_mem hpm)
        obtain ⟨before, o, after, hsplit, hoΓ, hbef⟩ := first_in Γ opts ⟨p, hpo, hpΓ⟩
        have hoT : o ∉ sel := hosel o (by rw [hsplit]; simp)
        have hoT' : o ∉ sel.toFinset := fun h => hoT (List.mem_toFinset.1 h)
        have hch := childrenA_ge (fun o fb =>
            recA T a b p₀ fuel (rem - 1) (o :: sel) fb (toggle o0 (T.u a o))
              (toggle o1 (T.v a o)) (toggle o2 (T.u b o)) (toggle o3 (T.v b o)))
          before o after forb (fun forb' hf =>
            ih (rem - 1) (o :: sel) forb' _ _ _ _ (List.nodup_cons.2 ⟨hoT, hnd⟩)
              (List.cons_ne_nil _ _)
              (fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hx
                · exact hoΓ
                · exact hsel x hx)
              (fun x hx => by
                rcases (hf x).1 hx with h4 | h4
                · exact hbef x h4
                · exact hforb x h4)
              (by rw [List.length_cons]; omega)
              (by rw [List.toFinset_cons]; exact h0.insert hoT')
              (by rw [List.toFinset_cons]; exact h1.insert hoT')
              (by rw [List.toFinset_cons]; exact h2.insert hoT')
              (by rw [List.toFinset_cons]; exact h3.insert hoT'))
        rw [hsplit]
        show BIG ≤ 1 + childrenA _ (before ++ o :: after) forb
        omega

end Search

/-! ### From `BadA` to a job -/

theorem pair_exists : ∀ a < 8, ∀ b < 8, a < b → ∃ i < 28, pairList.getD i (0, 0) = (a, b) := by
  decide

theorem jobsA_bad (T : Tabs) (F : Facts T) (W : ℕ) (S : Finset (ℕ × ℕ)) (h : BadA T W S) :
    ∃ j < numJobsT T W, BIG ≤ runJob T W j := by
  obtain ⟨hS, a, b, p₀, hab, hb8, hocc, ⟨a', ha'⟩, hpmin, hanch⟩ := h
  have ha8 : a < 8 := by omega
  have hne : a ≠ b := Nat.ne_of_lt hab
  obtain ⟨hsl, hcard⟩ := card_eq_two_mul_of_two_slices hS.pos hne hocc
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ, Γ = Code01.slice S a := ⟨_, rfl⟩
  have hΓb : Γ = Code01.slice S b := hΓdef.trans hsl
  have hmemA : ∀ p, p ∈ Γ ↔ (a, p) ∈ S := fun p => by rw [hΓdef, Code01.mem_slice]
  have hmemB : ∀ p, p ∈ Γ ↔ (b, p) ∈ S := fun p => by rw [hΓb, Code01.mem_slice]
  have hΓP : ∀ p ∈ Γ, p < T.P := fun p hp => (hS.valid _ ((hmemA p).1 hp)).2
  have hΓ : ∀ k, FibEven (clsA T a b k) Γ := by
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    have e3 : FibEven (clsA T a b 3) Γ := by
      rw [hΓb]; exact fibEven_slice hS.hv b
    rcases hk with rfl | rfl | rfl | hk
    · rw [hΓdef]; exact fibEven_slice hS.hu a
    · rw [hΓdef]; exact fibEven_slice hS.hv a
    · rw [hΓb]; exact fibEven_slice hS.hu b
    · rw [clsA_ge3 T a b k hk]; exact e3
  have hp₀Γ : p₀ ∈ Γ := by
    rcases hocc _ ha' with h1 | h1
    · have h2 : a' = a := h1
      rw [hmemA, ← h2]; exact ha'
    · have h2 : a' = b := h1
      rw [hmemB, ← h2]; exact ha'
  have hp₀ : ∀ p ∈ Γ, p₀ ≤ p := fun p hp => hpmin _ ((hmemA p).1 hp)
  have hmin : ∀ X, X ⊆ Γ → X.Nonempty → (∀ k, FibEven (clsA T a b k) X) → X = Γ := by
    intro X hXΓ hXne hX
    obtain ⟨SX, hSX⟩ : ∃ SX, SX = X.image (Prod.mk a) ∪ X.image (Prod.mk b) := ⟨_, rfl⟩
    have hdisj := image_mk_disjoint X X hne
    have hsub : SX ⊆ S := by
      rw [hSX]
      intro e he
      rcases Finset.mem_union.1 he with h1 | h1
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
        exact (hmemA x).1 (hXΓ hx)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
        exact (hmemB x).1 (hXΓ hx)
    have hSXne : SX.Nonempty := by
      obtain ⟨x, hx⟩ := hXne
      exact ⟨(a, x), by rw [hSX]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩
    have hpos : PosEven SX := by
      intro p
      rw [hSX, fib_union_of_disjoint hdisj, fib_snd_image, fib_snd_image]
      exact ⟨_, rfl⟩
    have hu : FibEven (vtx T.u) SX := by
      intro z
      rw [hSX, fib_union_of_disjoint hdisj, fib_vtx_image, fib_vtx_image]
      by_cases h1 : z.1 = a
      · rw [if_pos h1, if_neg (fun h2 => hne (h1.symm.trans h2)), Nat.add_zero]
        exact hX 0 z.2
      · rw [if_neg h1, Nat.zero_add]
        by_cases h2 : z.1 = b
        · rw [if_pos h2]; exact hX 2 z.2
        · rw [if_neg h2]; exact Even.zero
    have hv : FibEven (vtx T.v) SX := by
      intro z
      rw [hSX, fib_union_of_disjoint hdisj, fib_vtx_image, fib_vtx_image]
      by_cases h1 : z.1 = a
      · rw [if_pos h1, if_neg (fun h2 => hne (h1.symm.trans h2)), Nat.add_zero]
        exact hX 1 z.2
      · rw [if_neg h1, Nat.zero_add]
        by_cases h2 : z.1 = b
        · rw [if_pos h2]; exact hX 3 z.2
        · rw [if_neg h2]; exact Even.zero
    have heq := hS.minimal SX hsub hSXne hpos hu hv
    apply Finset.Subset.antisymm hXΓ
    intro p hp
    have h1 : (a, p) ∈ SX := by rw [heq]; exact (hmemA p).1 hp
    rw [hSX] at h1
    rcases Finset.mem_union.1 h1 with h2 | h2
    · obtain ⟨x, hx, h3⟩ := Finset.mem_image.1 h2
      rw [← (Prod.mk.inj h3).2]; exact hx
    · obtain ⟨x, _, h3⟩ := Finset.mem_image.1 h2
      exact absurd (Prod.mk.inj h3).1.symm hne
  have hnot : ∀ sel : List ℕ, (∀ p, p ∈ sel ↔ p ∈ Γ) →
      T.isStab (sel.flatMap fun p => [T.q a p, T.q b p]) = false := by
    intro sel hsel
    apply hS.notStab
    intro x
    unfold qset
    rw [List.mem_flatMap, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨(a, p), (hmemA p).1 ((hsel p).1 hp), rfl⟩
      · exact ⟨(b, p), (hmemB p).1 ((hsel p).1 hp), rfl⟩
    · rintro ⟨⟨a'', p⟩, he, rfl⟩
      rcases hocc _ he with h1 | h1
      · have h2 : a'' = a := h1
        subst h2
        exact ⟨p, (hsel p).2 ((hmemA p).2 he), by simp⟩
      · have h2 : a'' = b := h1
        subst h2
        exact ⟨p, (hsel p).2 ((hmemB p).2 he), by simp⟩
  have hΓc : 0 < Γ.card := Finset.card_pos.2 ⟨p₀, hp₀Γ⟩
  have hSc := hS.card
  rw [hcard, ← hΓdef] at hSc
  have e1 : ([p₀] : List ℕ).toFinset = {p₀} := by simp
  have hroot := recA_ge T F ha8 hb8 hΓP hΓ hp₀ hmin hnot (W + 1) (W / 2 - 1) [p₀] []
    [T.u a p₀] [T.v a p₀] [T.u b p₀] [T.v b p₀] (List.nodup_singleton _) (List.cons_ne_nil _ _)
    (fun p hp => by rw [List.mem_singleton.1 hp]; exact hp₀Γ) (fun p hp => by simp at hp)
    (by rw [List.length_singleton]; omega)
    (by rw [e1]; exact OddList.single (clsA T a b 0) p₀)
    (by rw [e1]; exact OddList.single (clsA T a b 1) p₀)
    (by rw [e1]; exact OddList.single (clsA T a b 2) p₀)
    (by rw [e1]; exact OddList.single (clsA T a b 3) p₀)
  obtain ⟨i, hi, hpair⟩ := pair_exists a ha8 b hb8 hab
  obtain ⟨r, hr, hrp⟩ := exists_root F (hΓP p₀ hp₀Γ) hanch
  obtain ⟨R, hR⟩ : ∃ R, R = 64 * T.step := ⟨_, rfl⟩
  rw [← hR] at hr
  have hRpos : 0 < R := by omega
  have hj1 : R * i + r < 28 * R := by
    have : R * i ≤ R * 27 := Nat.mul_le_mul_left R (by omega)
    omega
  refine ⟨R * i + r, ?_, ?_⟩
  · unfold numJobsT
    rw [← hR]
    omega
  · unfold runJob
    simp only [← hR]
    rw [if_pos hj1, Nat.mul_add_div hRpos, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hr, hpair, hrp]
    unfold rootA
    rw [if_neg (by omega)]
    exact hroot

end QEDVerify.Check01
