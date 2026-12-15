/-
Soundness of `check23`, part 5: the search.  If every path of length `D` below a state
consistent with `Us` returns `true`, there is a contradiction (the leaf rule is a hypothesis
here; it is proved in `Check23Leaf`).
-/
import QEDVerify.Check23Bound

namespace QEDVerify.Check23

theorem kid_true {T : Tab} {rec : List Bool → ByteArray → ℕ → Hint → Hint × Bool}
    {path : List Bool} {t1 : ℕ} {pr : PRes} (h : (kid T rec path t1 pr).2 = true)
    (hok : pr.ok = true) : (rec path.tail pr.st pr.w pr.h).2 = true := by
  unfold kid at h
  simpa [hok] using h

theorem branch_true {h2 : Hint} {a : Hint × Bool} {o : Hint → Hint × Bool} {ti tou : Bool}
    (h : (if (!(if ti = true then a else (h2, true)).2) = true then
            (if ti = true then a else (h2, true))
          else if tou = true then o (if ti = true then a else (h2, true)).1
          else (if ti = true then a else (h2, true))).2 = true) :
    (ti = true → a.2 = true) ∧ (tou = true → (o (if ti = true then a else (h2, true)).1).2 = true) := by
  cases ti <;> cases tou <;> cases ha : a.2 <;> simp_all

theorem search_sound {T : Tab} {Us : Finset ℕ} {W : ℕ} (hG : Good T Us) (hC : GoodCols T)
    (hW : Us.card ≤ W) (hleaf : ∀ st w, Inv Us T.n st w → leafOK T st w = true → False) :
    ∀ (fuel D : ℕ) (st : ByteArray) (w : ℕ) (h : Hint), Inv Us T.n st w →
      (∀ p : List Bool, p.length = D → (search T W fuel p st w h).2 = true) → False
  | 0, D, st, w, h, _, hall => by
    have := hall (List.replicate D true) List.length_replicate
    rw [search.eq_1] at this
    exact Bool.false_ne_true this
  | fuel + 1, D, st, w, h, hI, hall => by
    have hp0 := hall (List.replicate D true) List.length_replicate
    rw [search.eq_2] at hp0
    dsimp only at hp0
    split at hp0
    · -- leaf
      split at hp0
      · rename_i hl
        exact hleaf st w hI hl
      · exact Bool.false_ne_true hp0
    · rename_i hE
      rcases hB : bound T W st w { h with nodes := h.nodes + 1 } with ⟨b, h2⟩
      cases b with
      | prune k => exact bound_sound hG hC hW hI _ k (by rw [hB])
      | bad =>
        rw [hB] at hp0
        exact Bool.false_ne_true hp0
      | branch c =>
        rw [hB] at hp0
        dsimp only at hp0
        split at hp0
        · exact Bool.false_ne_true hp0
        · rename_i hqb
          have hq : (decide (pick T st h2 c < T.n) && isFree st (pick T st h2 c)) = true := by
            simpa using hqb
          obtain ⟨hqn, hqf⟩ := and_true' hq
          have hqn' := of_decide_eq_true hqn
          -- what every path of length `D` says about the two children
          have hbr : ∀ p : List Bool, p.length = D →
              (takeIn p = true → (kid T (search T W fuel) p h2.trail.size
                (prop T W propFuel (st.set! (pick T st h2 c) 1) (w + 1)
                  (hIn T (pick T st h2 c) h2))).2 = true) ∧
              (takeOut p = true → (kid T (search T W fuel) p h2.trail.size
                (prop T W propFuel (st.set! (pick T st h2 c) 2) w (hOut T (pick T st h2 c)
                  (if takeIn p = true then kid T (search T W fuel) p h2.trail.size
                    (prop T W propFuel (st.set! (pick T st h2 c) 1) (w + 1)
                      (hIn T (pick T st h2 c) h2)) else (h2, true)).1))).2 = true) := by
            intro p hp
            have h0 := hall p hp
            rw [search.eq_2] at h0
            dsimp only at h0
            rw [if_neg hE, hB] at h0
            dsimp only at h0
            rw [if_neg hqb] at h0
            exact branch_true (o := fun h' => kid T (search T W fuel) p h2.trail.size
              (prop T W propFuel (st.set! (pick T st h2 c) 2) w (hOut T (pick T st h2 c) h'))) h0
          by_cases hU : pick T st h2 c ∈ Us
          · -- the IN child follows `Us`
            obtain ⟨hok, hI2⟩ := prop_sound hG hW propFuel _ _ (hIn T (pick T st h2 c) h2)
              (inv_set_in hI hqn' hqf hU)
            cases D with
            | zero =>
              apply search_sound hG hC hW hleaf fuel 0 _ _ _ hI2
              intro p hp
              rw [List.length_eq_zero_iff] at hp
              subst hp
              exact kid_true ((hbr [] rfl).1 rfl) hok
            | succ d =>
              apply search_sound hG hC hW hleaf fuel d _ _ _ hI2
              intro p hp
              exact kid_true ((hbr (true :: p) (by simp [hp])).1 rfl) hok
          · -- the OUT child follows `Us`
            have hI1 := inv_set_out hI hqf hU
            cases D with
            | zero =>
              have hb := (hbr [] rfl).2 rfl
              obtain ⟨hok, hI2⟩ := prop_sound hG hW propFuel _ _ _ hI1
              apply search_sound hG hC hW hleaf fuel 0 _ _ _ hI2
              intro p hp
              rw [List.length_eq_zero_iff] at hp
              subst hp
              exact kid_true hb hok
            | succ d =>
              obtain ⟨hok, hI2⟩ := prop_sound hG hW propFuel _ _ (hOut T (pick T st h2 c) h2) hI1
              apply search_sound hG hC hW hleaf fuel d _ _ _ hI2
              intro p hp
              exact kid_true (pr := prop T W propFuel (st.set! (pick T st h2 c) 2) w
                (hOut T (pick T st h2 c) h2)) ((hbr (false :: p) (by simp [hp])).2 rfl) hok

end QEDVerify.Check23
