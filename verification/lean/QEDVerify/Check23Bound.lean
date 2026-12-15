/-
Soundness of `check23`, part 4: the bounds never prune a state consistent with a support `Us`
of size at most `W`.
-/
import QEDVerify.Check23Prop

namespace QEDVerify.Check23

/-- The column table lists every row of every qubit, and no list is longer than `maxcol`. -/
structure GoodCols (T : Tab) : Prop where
  mem : ∀ c q, q ∈ T.rows.getD c [] → c ∈ T.cols.getD q []
  len : ∀ q, (T.cols.getD q []).length ≤ T.maxcol
  msize : T.m = T.rows.size

theorem scan_nil_par (st : ByteArray) : (scan st []).par = false := rfl

theorem lt_of_odd {T : Tab} {st : ByteArray} {c : ℕ} (h : (scan st (T.rows.getD c [])).par = true) :
    c < T.rows.size := by
  by_contra hc
  have : T.rows.getD c [] = [] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl
  rw [this, scan_nil_par] at h
  exact Bool.false_ne_true h

/-- The weight bound in the form all three prune rules use. -/
theorem budget_lt_FU {Us : Finset ℕ} {n W : ℕ} {st : ByteArray} {w : ℕ} (hI : Inv Us n st w)
    (hW : Us.card ≤ W) (h : W - w < (FU Us st).card) : False := by
  have h1 := card_IN_FU hI.cons
  have h2 := hI.wle
  omega

/-! ### (b) the count of odd rows -/

theorem oddDist_sound {T : Tab} {st : ByteArray} : ∀ (L : List ℕ) (mk : ByteArray),
    T.rows.size ≤ mk.size → oddDist T st L mk = true →
      (∀ c ∈ L, (scan st (T.rows.getD c [])).par = true) ∧ L.Nodup ∧ ∀ c ∈ L, rd mk c ≠ 1
  | [], _, _, _ => by simp
  | c :: cs, mk, hs, h => by
    unfold oddDist at h
    obtain ⟨h12, h3⟩ := and_true' h
    obtain ⟨h1, h2⟩ := and_true' h12
    have h2' : rd mk c ≠ 1 := by simpa using h2
    have hcs : c < mk.size := Nat.lt_of_lt_of_le (lt_of_odd h1) hs
    obtain ⟨i1, i2, i3⟩ := oddDist_sound cs (mk.set! c 1) (by rw [size_set]; exact hs) h3
    have hnot : c ∉ cs := fun hc => i3 c hc (rd_set_self 1 hcs)
    refine ⟨?_, List.nodup_cons.2 ⟨hnot, i2⟩, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact h1
      · exact i1 c' hc'
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact h2'
      · have hne : c ≠ c' := fun he => hnot (he ▸ hc')
        rw [← rd_set_ne mk 1 hne]
        exact i3 c' hc'

theorem count_bound {T : Tab} {Us : Finset ℕ} {st : ByteArray} (hC : GoodCols T)
    (hcons : Cons Us st) (hG : Good T Us) (L : List ℕ) (hL : L.Nodup)
    (hodd : ∀ c ∈ L, (scan st (T.rows.getD c [])).par = true) :
    L.length ≤ T.maxcol * (FU Us st).card := by
  classical
  have hex : ∀ c ∈ L, ∃ q, q ∈ T.rows.getD c [] ∧ isFree st q = true ∧ q ∈ Us := by
    intro c hc
    obtain ⟨q, hq, hf, hu⟩ := row_odd hcons (hG.even c) (hodd c hc)
    exact ⟨q, hq, hf, hu⟩
  let g : ℕ → ℕ := fun c =>
    if h : ∃ q, q ∈ T.rows.getD c [] ∧ isFree st q = true ∧ q ∈ Us then h.choose else 0
  have hg : ∀ c ∈ L, g c ∈ T.rows.getD c [] ∧ isFree st (g c) = true ∧ g c ∈ Us := by
    intro c hc
    have h := hex c hc
    simp only [g, dif_pos h]
    exact h.choose_spec
  have h1 := Finset.card_le_mul_card_image (f := g) L.toFinset T.maxcol (by
    intro a _
    calc (L.toFinset.filter fun x => g x = a).card ≤ (T.cols.getD a []).toFinset.card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨hcL, hca⟩ := Finset.mem_filter.1 hc
          have := (hg c (List.mem_toFinset.1 hcL)).1
          rw [hca] at this
          exact List.mem_toFinset.2 (hC.mem c a this)
      _ ≤ (T.cols.getD a []).length := List.toFinset_card_le _
      _ ≤ T.maxcol := hC.len a)
  have h2 : (L.toFinset.image g).card ≤ (FU Us st).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
    have := hg c (List.mem_toFinset.1 hc)
    exact Finset.mem_filter.2 ⟨this.2.2, this.2.1⟩
  rw [List.toFinset_card_of_nodup hL] at h1
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)

/-! ### (c) packing -/

theorem markFree_size (st : ByteArray) (stamp : UInt8) : ∀ (l : List ℕ) (mk : ByteArray),
    (markFree st stamp l mk).size = mk.size
  | [], _ => rfl
  | q :: l, mk => by
    unfold markFree
    rw [markFree_size st stamp l]
    split
    · exact size_set _ _ _
    · rfl

theorem markFree_keep (st : ByteArray) (stamp : UInt8) : ∀ (l : List ℕ) (mk : ByteArray) (x : ℕ),
    rd mk x = stamp → rd (markFree st stamp l mk) x = stamp
  | [], _, _, h => h
  | q :: l, mk, x, h => by
    unfold markFree
    apply markFree_keep st stamp l
    split
    · rw [rd_set]
      split
      · rfl
      · exact h
    · exact h

theorem markFree_mem (st : ByteArray) (stamp : UInt8) : ∀ (l : List ℕ) (mk : ByteArray) (x : ℕ),
    x ∈ l → isFree st x = true → x < mk.size → rd (markFree st stamp l mk) x = stamp
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | q :: l, mk, x, hx, hf, hs => by
    unfold markFree
    by_cases hqx : q = x
    · subst hqx
      apply markFree_keep
      rw [if_pos hf]
      exact rd_set_self _ hs
    · have hx' : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h.symm hqx
        · exact h
      apply markFree_mem st stamp l _ x hx' hf
      split
      · rw [size_set]; exact hs
      · exact hs

theorem disj_sound {st marks : ByteArray} {stamp : UInt8} {l : List ℕ}
    (h : disj st marks stamp l = true) {q : ℕ} (hq : q ∈ l) (hf : isFree st q = true) :
    rd marks q ≠ stamp := by
  unfold disj at h
  have := List.all_eq_true.1 h q hq
  simpa [hf] using this

theorem pack_sound {T : Tab} {Us : Finset ℕ} {st : ByteArray} {stamp : UInt8} {budget : ℕ}
    (hcons : Cons Us st) (hG : Good T Us) :
    ∀ (L : List ℕ) (mk : ByteArray) (k : ℕ) (A : Finset ℕ), A ⊆ FU Us st → A.card = k →
      (∀ q ∈ A, rd mk q = stamp) → mk.size = T.n →
      (pack T st stamp budget L mk k).pruned = true → budget < (FU Us st).card
  | [], _, _, _, _, _, _, _, h => by simp [pack] at h
  | c :: cs, mk, k, A, hA, hk, hmk, hs, h => by
    unfold pack at h
    dsimp only at h
    split at h
    · simp at h
    · rename_i hp
      have hp' : (scan st (T.rows.getD c [])).par = true := by simpa using hp
      split at h
      · rename_i hd
        obtain ⟨q, hq, hf, hu⟩ := row_odd hcons (hG.even c) hp'
        have hqA : q ∉ A := fun hqA => disj_sound hd hq hf (hmk q hqA)
        have hA' : insert q A ⊆ FU Us st :=
          Finset.insert_subset (Finset.mem_filter.2 ⟨hu, hf⟩) hA
        have hk' : (insert q A).card = k + 1 := by
          rw [Finset.card_insert_of_notMem hqA, hk]
        split at h
        · rename_i hb
          have := Finset.card_le_card hA'
          omega
        · apply pack_sound hcons hG cs _ (k + 1) (insert q A) hA' hk' _ _ h
          · intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact markFree_mem st stamp _ mk x hq hf (by rw [hs]; exact hG.rowLt c x hq)
            · exact markFree_keep st stamp _ mk x (hmk x hx)
          · rw [markFree_size]; exact hs
      · exact pack_sound hcons hG cs mk k A hA hk hmk hs h

/-! ### The bound -/

theorem fresh_size (n : ℕ) : (ByteArray.mk (Array.replicate n (0 : UInt8))).size = n :=
  Array.size_replicate

theorem bound_sound {T : Tab} {Us : Finset ℕ} {W : ℕ} (hG : Good T Us) (hC : GoodCols T)
    (hW : Us.card ≤ W) {st : ByteArray} {w : ℕ} (hI : Inv Us T.n st w) (h : Hint) (k : ℕ)
    (hb : (bound T W st w h).1 = .prune k) : False := by
  unfold bound at hb
  dsimp only at hb
  split at hb
  · rename_i hWw
    split at hb
    · rename_i hp
      obtain ⟨q, -, hf, hu⟩ := row_odd hI.cons (hG.even _) hp
      have := succ_le_of_free hI hf hu
      omega
    · cases hb
  · rename_i hWw
    split at hb
    · rename_i hu
      split at hb
      · rename_i hd
        obtain ⟨h1, h2, -⟩ := oddDist_sound (T := T) (st := st) h.ulist.toList _
          (by show T.rows.size ≤ (Array.replicate T.m (0 : UInt8)).size
              rw [Array.size_replicate, hC.msize]) hd
        have hc := count_bound hC hI.cons hG _ h2 h1
        rw [Array.length_toList] at hc
        apply budget_lt_FU hI hW
        by_contra hn
        have : (W - w) * T.maxcol ≥ T.maxcol * (FU Us st).card := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      · cases hb
    · have key : ∀ (mk : ByteArray), mk.size = T.n → ∀ (s : UInt8) (h' : Hint) (L : List ℕ),
          (if (pack T st s (W - w) L mk 0).bad = true then (BRes.bad, h') else
            if (pack T st s (W - w) L mk 0).pruned = true then (BRes.prune 2, h')
            else (BRes.branch (order h).2, h')).1 = BRes.prune k → False := by
        intro mk hmk s h' L hb'
        split at hb'
        · cases hb'
        · split at hb'
          · rename_i hpr
            exact budget_lt_FU hI hW
              (pack_sound hI.cons hG _ _ 0 ∅ (Finset.empty_subset _) rfl (by simp) hmk hpr)
          · cases hb'
      split at hb <;> split at hb <;> rename_i hsz <;>
        first
        | exact key _ (fresh_size T.n) _ _ _ hb
        | exact key _ (by simpa using hsz) _ _ _ hb

end QEDVerify.Check23
