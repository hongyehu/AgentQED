/-
Soundness of `check23`, part 3: unit propagation keeps a consistent state consistent, and never
reports a conflict on it.
-/
import QEDVerify.Check23Inv

namespace QEDVerify.Check23

/-- What the proof needs about the syndrome rows of a table and the followed support `Us`:
rows lie in the range, and `Us` meets every row evenly (zero syndrome). -/
structure Good (T : Tab) (Us : Finset ℕ) : Prop where
  rowLt : ∀ c, ∀ q ∈ T.rows.getD c [], q < T.n
  even : ∀ c, RowEven Us (T.rows.getD c [])

theorem prop_sound {T : Tab} {Us : Finset ℕ} {W : ℕ} (hG : Good T Us) (hW : Us.card ≤ W) :
    ∀ (fuel : ℕ) (st : ByteArray) (w : ℕ) (h : Hint), Inv Us T.n st w →
      (prop T W fuel st w h).ok = true ∧
        Inv Us T.n (prop T W fuel st w h).st (prop T W fuel st w h).w
  | 0, st, w, h, hI => by
    rw [prop.eq_1]
    exact ⟨rfl, hI⟩
  | fuel + 1, st, w, h, hI => by
    rw [prop.eq_2]
    split
    next => exact ⟨rfl, hI⟩
    next =>
      dsimp only
      split
      next => exact prop_sound hG hW fuel st w _ hI
      next =>
        split
        next hp =>
          split
          next h0 =>
            exact (row_conflict hI.cons (hG.even _) hp (beq_iff_eq.1 h0)).elim
          next h0 =>
            split
            next h1 =>
              have h1' := beq_iff_eq.1 h1
              have hU := row_odd_one hI.cons (hG.even _) hp h1'
              have hff := scan_ff st (T.rows.getD h.queue.back! []) (by omega)
              split
              next hw =>
                have := succ_le_of_free hI hff.2 hU
                omega
              next hw =>
                exact prop_sound hG hW fuel _ _ _
                  (inv_set_in hI (hG.rowLt _ _ hff.1) hff.2 hU)
            next h1 => exact prop_sound hG hW fuel st w _ hI
        next hp =>
          have hp' : (scan st (T.rows.getD h.queue.back! [])).par = false := by
            simpa using hp
          split
          next h1 =>
            have h1' := beq_iff_eq.1 h1
            have hU := row_even_one hI.cons (hG.even _) hp' h1'
            have hff := scan_ff st (T.rows.getD h.queue.back! []) (by omega)
            exact prop_sound hG hW fuel _ _ _ (inv_set_out hI hff.2 hU)
          next h1 => exact prop_sound hG hW fuel st w _ hI

end QEDVerify.Check23
