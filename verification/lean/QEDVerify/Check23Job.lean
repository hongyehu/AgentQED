/-
Soundness of `check23`, part 6: the jobs cover every root and every decision prefix.  If every
job is `true`, no support `Us` (nonempty, inside the range, at most `W` qubits, even on every
row) passes the leaf rule's hypothesis.
-/
import QEDVerify.Check23Search

namespace QEDVerify.Check23

theorem bitsOf_surj : ∀ (D : ℕ) (p : List Bool), p.length = D → ∃ x < 2 ^ D, bitsOf D x = p
  | 0, [], _ => ⟨0, by norm_num, rfl⟩
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | d + 1, b :: p, h => by
    obtain ⟨x, hx, hb⟩ := bitsOf_surj d p (by simpa using h)
    refine ⟨(if b then 1 else 0) + 2 * x, ?_, ?_⟩
    · rw [pow_succ]
      cases b <;> simp <;> omega
    · show (((if b then 1 else 0) + 2 * x) % 2 == 1) :: bitsOf d (((if b then 1 else 0) + 2 * x) / 2)
        = b :: p
      have h1 : ((if b then 1 else 0) + 2 * x) / 2 = x := by cases b <;> simp <;> omega
      rw [h1, hb]
      cases b <;> simp <;> omega

theorem rd_initSt (n r q : ℕ) :
    rd (initSt n r) q = if q < n then (if q < r then 2 else if q = r then 1 else 0) else 0 := by
  rw [rd_eq]
  unfold initSt
  rw [Array.getD_eq_getD_getElem?]
  by_cases hq : q < n
  · rw [Array.getElem?_ofFn, dif_pos hq, if_pos hq]
    rfl
  · rw [Array.getElem?_ofFn, dif_neg hq, if_neg hq]
    rfl

theorem size_initSt (n r : ℕ) : (initSt n r).size = n := by
  unfold initSt
  exact Array.size_ofFn

theorem inv_initSt {Us : Finset ℕ} {n r : ℕ} (hr : r ∈ Us) (hrn : r < n)
    (hmin : ∀ q ∈ Us, r ≤ q) : Inv Us n (initSt n r) 1 := by
  refine ⟨size_initSt n r, ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    rw [rd_initSt] at hq
    split_ifs at hq with h1 h2 h3 <;>
      first | exact absurd hq (by decide) | (rw [h3]; exact hr)
  · intro q hq hqU
    rw [rd_initSt] at hq
    split_ifs at hq with h1 h2 h3 <;>
      first | exact absurd hq (by decide) | exact absurd (hmin q hqU) (by omega)
  · have : r ∈ INs (initSt n r) := by
      rw [mem_INs, rd_initSt, if_pos hrn, if_neg (Nat.lt_irrefl r), if_pos rfl]
    exact Finset.card_pos.2 ⟨r, this⟩

theorem jobs_sound {T : Tab} {Us : Finset ℕ} {W D : ℕ} (hG : Good T Us) (hC : GoodCols T)
    (hW : Us.card ≤ W) (hne : Us.Nonempty) (hlt : ∀ q ∈ Us, q < T.n)
    (hleaf : ∀ st w, Inv Us T.n st w → leafOK T st w = true → False)
    (hjobs : ∀ j, j < T.n * 2 ^ D → (runJob T W D j).2 = true) : False := by
  set r := Us.min' hne with hrdef
  have hr : r ∈ Us := Finset.min'_mem Us hne
  have hmin : ∀ q ∈ Us, r ≤ q := fun q hq => Finset.min'_le Us q hq
  have hrn : r < T.n := hlt r hr
  have hW0 : W ≠ 0 := by
    have := Finset.card_pos.2 hne
    omega
  obtain ⟨hok, hI⟩ := prop_sound hG hW propFuel _ _ (rootHint T r) (inv_initSt hr hrn hmin)
  apply search_sound hG hC hW hleaf (T.n + 1) D _ _ _ hI
  intro p hp
  obtain ⟨x, hx, hbx⟩ := bitsOf_surj D p hp
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have hj : r * 2 ^ D + x < T.n * 2 ^ D := by
    have : (r + 1) * 2 ^ D ≤ T.n * 2 ^ D := Nat.mul_le_mul_right _ hrn
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have h1 := hjobs _ hj
  have hdiv : (r * 2 ^ D + x) / 2 ^ D = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hmod : (r * 2 ^ D + x) % 2 ^ D = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  unfold runJob at h1
  dsimp only at h1
  rw [hdiv, hmod, hbx] at h1
  have hc : (W == 0 || decide (T.n ≤ r)) = false := by
    simp [hW0]
    omega
  rw [hc, if_neg Bool.false_ne_true, if_pos hok] at h1
  exact h1

end QEDVerify.Check23
