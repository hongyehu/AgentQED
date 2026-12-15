/-
Verified checker, generation 2: the listing of the words of one slice is complete
(`listing2_compl`), with its three ways of finishing a word:

* the affine shortcut (C8-R12): `kcert_decomp` and `kenum_compl`;
* the dictionary of words of at most three qubits (C8-R11): the dictionary is built by the
  listing of generation 1 with no known cell, so its completeness is `listing_compl` of
  generation 1 (`buildDict_compl`);
* branching on an unsatisfied row, as in generation 1, with the stop rule `stopRule2`.
-/
import QEDVerify.Check08v2Bounds

namespace QEDVerify.Check08v2

open QEDVerify QEDVerify.Check08

/-! ### Packed words -/

theorem unpack_pack : ∀ (L : List ℕ) (f : ℕ), L.length ≤ f → (∀ q ∈ L, q < 255) →
    unpackW f (packW L) = L := by
  intro L
  induction L with
  | nil =>
    intro f _ _
    cases f with
    | zero => rfl
    | succ f => simp [unpackW, packW]
  | cons q r ih =>
    intro f hf hq
    cases f with
    | zero =>
      rw [List.length_cons] at hf
      omega
    | succ f =>
      have hq0 := hq q List.mem_cons_self
      have hne : ¬ (q + 1 + 256 * packW r = 0) := by omega
      have h1 : (q + 1 + 256 * packW r) % 256 - 1 = q := by omega
      have h2 : (q + 1 + 256 * packW r) / 256 = packW r := by omega
      simp only [unpackW, packW, hne, ↓reduceIte, h1, h2]
      rw [ih f (by rw [List.length_cons] at hf; omega)
        (fun x hx => hq x (List.mem_cons_of_mem _ hx))]

/-! ### The dictionary -/

/-- The word `L` (if it can be packed) is filed in the dictionary `m` under its syndrome. -/
def DictWt (t : SliceTab) (e : ℕ) (L : List ℕ) (m : Dict) : Prop :=
  L.length ≤ 3 → (∀ q ∈ L, q < 255) →
    ∃ p ∈ m.getD (sigCell t L e) [], (unpackW 3 p).Perm L

theorem dictWt_perm (t : SliceTab) (e : ℕ) (L L' : List ℕ) (m : Dict) (h : L.Perm L')
    (hw : DictWt t e L m) : DictWt t e L' m := by
  intro hlen hq
  obtain ⟨p, hp, hperm⟩ := hw (by rw [h.length_eq]; exact hlen)
    (fun q hq' => hq q (h.mem_iff.1 hq'))
  refine ⟨p, ?_, hperm.trans h⟩
  rw [← sigCell_perm t e h]
  exact hp

theorem dictWt_emit (t : SliceTab) (e : ℕ) (L : List ℕ) (m : Dict) :
    DictWt t e L (dictEmit t e L m) := by
  intro hlen hq
  refine ⟨packW L, ?_, ?_⟩
  · unfold dictEmit
    rw [Std.HashMap.getD_insert]
    have h1 : (sigCellD t L e == sigCell t L e) = true := beq_self_eq_true _
    rw [ite_eq_left h1]
    exact List.mem_cons_self
  · rw [unpack_pack L 3 hlen hq]

theorem dictWt_pers (t : SliceTab) (e : ℕ) (L L' : List ℕ) (m : Dict) (hw : DictWt t e L m) :
    DictWt t e L (dictEmit t e L' m) := by
  intro hlen hq
  obtain ⟨p, hp, hperm⟩ := hw hlen hq
  refine ⟨p, ?_, hperm⟩
  unfold dictEmit
  rw [Std.HashMap.getD_insert]
  by_cases hk : (sigCellD t L' e == sigCell t L e) = true
  · rw [ite_eq_left hk]
    have hk' : sigCellD t L' e = sigCell t L e := beq_iff_eq.1 hk
    rw [hk']
    exact List.mem_cons_of_mem _ hp
  · rw [ite_eq_right hk]
    exact hp

/-- **The dictionary contains every word of at most three qubits of the slice** (up to the
order of its entries), under its syndrome in the cell. -/
theorem buildDict_compl (t : SliceTab) (e : ℕ)
    (hcw : ∀ e, e < t.E → ∀ l, l < t.nQ → (bitSet (t.c l e)).card ≤ t.cwAt e)
    (hinc : ∀ e, e < t.E → ∀ l, l < t.nQ → ∀ b, (t.c l e).testBit b = true → l ∈ t.incAt e b)
    (hall : t.allq = List.range t.nQ) (hban : ∀ i, t.ban0.getD i false = false)
    (hnQ : t.nQ < 256) (T : List ℕ) (hnd : T.Nodup) (hT : ∀ l ∈ T, l < t.nQ)
    (hlen : T.length ≤ 3) :
    ∃ p ∈ (buildDict t e).getD (sigCell t T e) [], (unpackW 3 p).Perm T := by
  have key := listing_compl t [] (dictEmit t e) id
    (fun e he => absurd he List.not_mem_nil) hcw hinc hall (DictWt t e)
    (fun L L' a h hw => dictWt_perm t e L L' a h hw)
    (fun L a => dictWt_emit t e L a)
    (fun L L' a hw => dictWt_pers t e L L' a hw)
    (fun L a hw => hw)
    3 #[] [] ⟨0, t.ban0⟩ ∅ T hnd hT
    (fun l _ => by
      show (decide (l < 0) || t.ban0.getD l false) = false
      rw [hban l]
      simp)
    hlen (fun e he => absurd he List.not_mem_nil)
  rw [List.append_nil] at key
  exact key hlen (fun q hq => by have := hT q hq; omega)

/-- The dictionaries of the tables are the ones `buildDict` defines. -/
def DictOK (c : Ctx2) : Prop :=
  ∀ v, v < c.base.NS → ∀ e, e < (c.base.tab v).E → c.dictAt v e = buildDict (c.base.tab v) e

theorem pickCell_fold (c : Ctx2) (v : ℕ) (sig : Array ℕ) :
    ∀ (K : List ℕ) (best : Option (ℕ × List ℕ)) (e : ℕ) (l : List ℕ),
      K.foldl (fun best e =>
        match best with
        | none => some (e, (c.dictAt v e).getD (sig.getD e 0) [])
        | some (e0, l0) =>
          if ((c.dictAt v e).getD (sig.getD e 0) []).length < l0.length then
            some (e, (c.dictAt v e).getD (sig.getD e 0) [])
          else some (e0, l0)) best = some (e, l) →
      best = some (e, l) ∨ (e ∈ K ∧ l = (c.dictAt v e).getD (sig.getD e 0) []) := by
  intro K
  induction K with
  | nil =>
    intro best e l h
    exact Or.inl h
  | cons x K ih =>
    intro best e l h
    rw [List.foldl_cons] at h
    rcases ih _ e l h with h1 | ⟨h1, h2⟩
    · cases best with
      | none =>
        simp only at h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        exact Or.inr ⟨List.mem_cons_self, rfl⟩
      | some b =>
        obtain ⟨e0, l0⟩ := b
        simp only at h1
        split at h1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
          exact Or.inr ⟨List.mem_cons_self, rfl⟩
        · exact Or.inl h1
    · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem dictBucket_spec {c : Ctx2} {v : ℕ} {K : List ℕ} {sig : Array ℕ} {left : ℕ}
    {bucket : List ℕ} (h : dictBucket c v K sig left = some bucket) :
    left ≤ 3 ∧ (c.base.tab v).nQ < 256 ∧
      ∃ e ∈ K, bucket = (c.dictAt v e).getD (sig.getD e 0) [] := by
  unfold dictBucket at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := Bridge.and_true' hc
    refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, ?_⟩
    split at h
    · rename_i e l hp
      have hl : l = bucket := Option.some.inj h
      unfold pickCell at hp
      rcases pickCell_fold c v sig K none e l hp with h3 | ⟨h3, h4⟩
      · simp at h3
      · exact ⟨e, h3, by rw [← hl]; exact h4⟩
    · simp at h
  · simp at h

/-! ### Folding over a bucket, trying a word, an affine candidate -/

theorem foldl_pers {α β : Type} (g : β → α → α) (R : α → Prop) (hg : ∀ p a, R a → R (g p a)) :
    ∀ (l : List β) (a : α), R a → R (l.foldl (fun a' p => g p a') a) := by
  intro l
  induction l with
  | nil =>
    intro a h
    exact h
  | cons x r ih =>
    intro a h
    rw [List.foldl_cons]
    exact ih _ (hg x a h)

theorem foldl_est {α β : Type} (g : β → α → α) (R : α → Prop) (hg : ∀ p a, R a → R (g p a))
    (p0 : β) (hp0 : ∀ a, R (g p0 a)) :
    ∀ (l : List β) (a : α), p0 ∈ l → R (l.foldl (fun a' p => g p a') a) := by
  intro l
  induction l with
  | nil =>
    intro a h
    exact absurd h List.not_mem_nil
  | cons x r ih =>
    intro a h
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with h1 | h1
    · rw [← h1]
      exact foldl_pers g R hg r _ (hp0 a)
    · exact ih _ h1

theorem tryWord_pers {α : Type} (t : SliceTab) (K : List ℕ) (emit : List ℕ → α → α) (left : ℕ)
    (sig : Array ℕ) (w : List ℕ) (ban : Ban) (R : α → Prop) (hemit : ∀ L a, R a → R (emit L a))
    (p : ℕ) (a : α) (h : R a) : R (tryWord t K emit left sig w ban p a) := by
  unfold tryWord
  split
  · exact hemit _ _ h
  · exact h

theorem affLeaf_pers {α : Type} (t : SliceTab) (K : List ℕ) (emit : List ℕ → α → α) (left : ℕ)
    (sig : Array ℕ) (w : List ℕ) (ban : Ban) (R : α → Prop) (hemit : ∀ L a, R a → R (emit L a))
    (z : ℕ) (a : α) (h : R a) : R (affLeaf t K emit left sig w ban z a) := by
  unfold affLeaf
  split
  · exact h
  · split
    · exact hemit _ _ h
    · exact h

/-- The checks of `tryWord` and `affLeaf` pass for a list `P` that is a permutation of a
solution `T`. -/
theorem checks_pass (t : SliceTab) (K : List ℕ) (sig : Array ℕ) (ban : Ban) (T P : List ℕ)
    (hP : P.Perm T) (hban : ∀ l ∈ T, ban.mem l = false)
    (hcl : ∀ e ∈ K, sig.getD e 0 = sigCell t T e) :
    (P.all (fun q => !ban.mem q) && K.all (fun e => sigCellD t P e == sig.getD e 0)) = true := by
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro q hq
    rw [hban q (hP.mem_iff.1 hq)]
    rfl
  · intro e he
    rw [beq_iff_eq, hcl e he]
    exact sigCell_perm t e hP

/-! ### What the affine shortcut needs from the tables -/

theorem getD_none_of_le {α : Type} (xs : Array (Option α)) (i : ℕ) (h : xs.size ≤ i) :
    xs.getD i none = none := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem affCert_spec {c : Ctx2} (h : chkAcert c = true) {v : ℕ} (hv : v < c.base.NS)
    {K : List ℕ} {k : KCert} (hk : affCert c v K = some k) :
    KOK (c.base.tab v) k ∧ k.cells = K := by
  unfold affCert at hk
  split at hk
  · rename_i k' hget
    split at hk
    · rename_i hc
      obtain ⟨h1, -⟩ := Bridge.and_true' hc
      have hkk : k' = k := Option.some.inj hk
      rw [← hkk]
      refine ⟨?_, beq_iff_eq.1 h1⟩
      unfold chkAcert at h
      have h0 := Bridge.allR_iff.1 h v hv
      have hm : maskOf K < (c.acert.getD v #[]).size := by
        by_contra hcon
        have h2 : (c.acert.getD v #[]).getD (maskOf K) none = none :=
          getD_none_of_le _ _ (Nat.le_of_not_lt hcon)
        rw [h2] at hget
        simp at hget
      have h3 := Bridge.allR_iff.1 h0 (maskOf K) hm
      rw [hget] at h3
      exact KOK.of_chk h3
    · simp at hk
  · simp at hk

/-! ### The listing -/

theorem listing2_pers {α : Type} (c : Ctx2) (v : ℕ) (K : List ℕ) (emit : List ℕ → α → α)
    (tick : α → α) (R : α → Prop) (hemit : ∀ L a, R a → R (emit L a))
    (htick : ∀ a, R a → R (tick a)) :
    ∀ (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban) (a : α),
      R a → R (listing2 c v K emit tick left sig w ban a) := by
  intro left
  induction left with
  | zero =>
    intro sig w ban a ha
    simp only [listing2]
    split
    · exact htick a ha
    · exact hemit w _ (htick a ha)
  | succ left ih =>
    intro sig w ban a ha
    simp only [listing2]
    split
    · exact htick a ha
    · split
      · exact kenum_pers _ R (fun z a' h => affLeaf_pers _ _ _ _ _ _ _ R hemit z a' h) _ _ _
          (htick a ha)
      · split
        · exact foldl_pers _ R (fun p a' h => tryWord_pers _ _ _ _ _ _ _ R hemit p a' h) _ _
            (htick a ha)
        · split
          · exact branch_pers R _ (fun q b a' ha' => ih _ _ _ _ ha') _ _ _ (htick a ha)
          · exact branch_pers R _ (fun q b a' ha' => ih _ _ _ _ ha') _ _ _
              (hemit w _ (htick a ha))

/-- **Completeness of the listing of generation 2.**  As `listing_compl` of generation 1: every
set `T` of at most `left` unbanned local qubits whose syndrome equals the residual `sig` on the
known cells is passed to `emit` (as `T ++ w`, up to order). -/
theorem listing2_compl {α : Type} (c : Ctx2) (v : ℕ) (hv : v < c.base.NS)
    (hadj : chkAdj c = true) (hcols : chkCols c.base = true) (hmisc : chkMisc c.base = true)
    (hacert : chkAcert c = true) (hdict : DictOK c)
    (K : List ℕ) (hK : ∀ e ∈ K, e < (c.base.tab v).E) (emit : List ℕ → α → α) (tick : α → α)
    (Wt : List ℕ → α → Prop)
    (hperm : ∀ L L' a, L.Perm L' → Wt L a → Wt L' a)
    (hest : ∀ L a, Wt L (emit L a))
    (hpe : ∀ L L' a, Wt L a → Wt L (emit L' a))
    (hpt : ∀ L a, Wt L a → Wt L (tick a)) :
    ∀ (left : ℕ) (sig : Array ℕ) (w : List ℕ) (ban : Ban) (a : α) (T : List ℕ),
      T.Nodup → (∀ l ∈ T, l < (c.base.tab v).nQ) → (∀ l ∈ T, ban.mem l = false) →
      T.length ≤ left → (∀ e ∈ K, sig.getD e 0 = sigCell (c.base.tab v) T e) →
      Wt (T ++ w) (listing2 c v K emit tick left sig w ban a) := by
  have hcw : ∀ e, e < (c.base.tab v).E → ∀ l, l < (c.base.tab v).nQ →
      (bitSet ((c.base.tab v).c l e)).card ≤ (c.base.tab v).cwAt e :=
    fun e he l hl => (cols_all hcols hv he hl).1
  have hinc : ∀ e, e < (c.base.tab v).E → ∀ l, l < (c.base.tab v).nQ → ∀ b,
      ((c.base.tab v).c l e).testBit b = true → l ∈ (c.base.tab v).incAt e b :=
    fun e he l hl => (cols_all hcols hv he hl).2.2
  have hall := (misc_facts hmisc hv).1
  have hban0 := (misc_facts hmisc hv).2
  intro left
  induction left with
  | zero =>
    intro sig w ban a T hnd hT _ hlen hcl
    have hstop := stopRule2_false hadj hcols hv K hK sig 0 T hnd hT hlen hcl
    have hT0 : T = [] := by
      cases T with
      | nil => rfl
      | cons x r =>
        rw [List.length_cons] at hlen
        omega
    subst hT0
    simp only [listing2, hstop, Bool.false_eq_true, ↓reduceIte]
    exact hest w _
  | succ left ih =>
    intro sig w ban a T hnd hT hban hlen hcl
    have hstop := stopRule2_false hadj hcols hv K hK sig (left + 1) T hnd hT hlen hcl
    have hestB : ∀ q b a', q ∈ T → (∀ i ∈ T, i ≠ q → b.mem i = false) →
        Wt (T ++ w) (listing2 c v K emit tick left
          (xorSig (c.base.tab v).E sig ((c.base.tab v).col.getD q #[])) (q :: w) b a') := by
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
        rw [xorSig_getD _ _ _ (hK e he), hcl e he,
          sigCell_perm (c.base.tab v) e (List.perm_cons_erase hq), sigCell_cons]
        exact xor_cancel2 _ _
    have hpersB : ∀ q b a', Wt (T ++ w) a' →
        Wt (T ++ w) (listing2 c v K emit tick left
          (xorSig (c.base.tab v).E sig ((c.base.tab v).col.getD q #[])) (q :: w) b a') := by
      intro q b a' ha'
      exact listing2_pers c v K emit tick (Wt (T ++ w)) (fun L a h => hpe _ L a h)
        (fun a h => hpt _ a h) _ _ _ _ _ ha'
    simp only [listing2, hstop, Bool.false_eq_true, ↓reduceIte]
    split
    · -- affine shortcut
      rename_i k hk
      obtain ⟨hkok, hcells⟩ := affCert_spec hacert hv hk
      have hdec := kcert_decomp hkok T hnd hT (fun e => sig.getD e 0)
        (fun e he => hcl e (by rw [← hcells]; exact he))
      apply kenum_compl _ (Wt (T ++ w))
        (fun z a' h => affLeaf_pers _ _ _ _ _ _ _ (Wt (T ++ w)) (fun L a h => hpe _ L a h) z a' h)
        (fun i => (maskOf T).testBit (k.free.getD i 0)) k.basis 0
      intro a'
      rw [← hdec]
      have hP := bitsDesc_maskOf T hnd (c.base.tab v).nQ hT
      have hw1 : ¬ (left + 1 < popcChunks 64 (maskOf T) 0) := by
        have h1 := popcChunks_le 64 (maskOf T) 0
        rw [card_bitSet_maskOf T hnd] at h1
        omega
      unfold affLeaf
      rw [ite_eq_right hw1, ite_eq_left (checks_pass _ K sig ban T _ hP hban hcl)]
      exact hperm _ _ _ (hP.append_right w) (hest _ _)
    · split
      · -- dictionary
        rename_i bucket hb
        obtain ⟨hl3, hnQ, e, he, hbe⟩ := dictBucket_spec hb
        obtain ⟨p, hp, hpT⟩ := buildDict_compl (c.base.tab v) e hcw hinc hall hban0 hnQ T hnd hT
          (by omega)
        have hpb : p ∈ bucket := by
          rw [hbe, hdict v hv e (hK e he), hcl e he]
          exact hp
        apply foldl_est _ (Wt (T ++ w))
          (fun p a' h => tryWord_pers _ _ _ _ _ _ _ (Wt (T ++ w)) (fun L a h => hpe _ L a h) p a' h)
          p _ _ _ hpb
        intro a'
        have hlen' : (decide ((unpackW 3 p).length ≤ left + 1)) = true := by
          rw [decide_eq_true_eq, hpT.length_eq]
          exact hlen
        have hchk := checks_pass (c.base.tab v) K sig ban T _ hpT hban hcl
        obtain ⟨hc1, hc2⟩ := Bridge.and_true' hchk
        unfold tryWord
        rw [ite_eq_left (by rw [hlen', hc1, hc2]; rfl)]
        exact hperm _ _ _ (hpT.append_right w) (hest _ _)
      · split
        · -- an unsatisfied row
          rename_i e hfo
          have he : e ∈ K := List.mem_of_find?_eq_some hfo
          have hne : sig.getD e 0 ≠ 0 := by
            have h1 : (sig.getD e 0 != 0) = true :=
              List.find?_some (p := fun e => sig.getD e 0 != 0) (l := K) hfo
            exact bne_iff_ne.1 h1
          have hbit := pickBit_spec hne
          obtain ⟨l, hl, hlb⟩ : ∃ l ∈ T,
              ((c.base.tab v).c l e).testBit (pickBit (sig.getD e 0)) = true := by
            apply testBit_sigCell_exists
            rw [← hcl e he]
            exact hbit
          refine branch_compl (Wt (T ++ w))
            (fun q ban' a' =>
              listing2 c v K emit tick left
                (xorSig (c.base.tab v).E sig ((c.base.tab v).col.getD q #[])) (q :: w) ban' a')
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
                listing2 c v K emit tick left
                  (xorSig (c.base.tab v).E sig ((c.base.tab v).col.getD q #[])) (q :: w) ban' a')
              T hpersB hestB _ _ _ hban ⟨q, ?_, hq⟩
            rw [hall]
            exact List.mem_range.2 (hT q hq)

end QEDVerify.Check08v2
