/-
Soundness of `check23`, part 1: the state array, row scans, the invariant of the search.

The search follows a set `Us : Finset ℕ` (the support of a least-weight logical operator).  A
state `st` is *consistent* with `Us` when every IN qubit (`rd st q = 1`) lies in `Us` and no OUT
qubit (`rd st q = 2`) does.  `Inv Us n st w`: consistent, `st.size = n`, and `w` is at most the
number of IN qubits.
-/
import QEDVerify.Check23Def
import Mathlib

namespace QEDVerify.Check23

/-! ### Booleans -/

theorem and_true' {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-! ### The state array -/

theorem rd_eq (a : ByteArray) (i : ℕ) : rd a i = a.data.getD i 0 := by
  cases a with
  | mk bs =>
    unfold rd
    have hs : ({ data := bs } : ByteArray).size = bs.size := rfl
    by_cases h : i < bs.size
    · rw [dif_pos (hs ▸ h)]
      simp [ByteArray.get, Array.getD, h]
    · rw [dif_neg (hs ▸ h)]
      simp [Array.getD, show ¬ i < bs.size from h]

theorem size_set (a : ByteArray) (i : ℕ) (v : UInt8) : (a.set! i v).size = a.size := by
  cases a
  simp [ByteArray.set!, ByteArray.size]

theorem rd_set (a : ByteArray) (i j : ℕ) (v : UInt8) :
    rd (a.set! i v) j = if i = j ∧ i < a.size then v else rd a j := by
  cases a with
  | mk bs =>
    rw [rd_eq, rd_eq]
    show (bs.set! i v).getD j 0 = if i = j ∧ i < bs.size then v else bs.getD j 0
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i < bs.size
      · simp [hi]
      · simp [hi]
    · simp [hij]

theorem rd_set_self {a : ByteArray} {i : ℕ} (v : UInt8) (h : i < a.size) :
    rd (a.set! i v) i = v := by
  rw [rd_set, if_pos ⟨rfl, h⟩]

theorem rd_set_ne (a : ByteArray) {i j : ℕ} (v : UInt8) (h : i ≠ j) :
    rd (a.set! i v) j = rd a j := by
  rw [rd_set, if_neg (fun h' => h h'.1)]

theorem rd_of_ge {a : ByteArray} {i : ℕ} (h : a.size ≤ i) : rd a i = 0 := by
  unfold rd
  rw [dif_neg (by omega)]

theorem isFree_iff (st : ByteArray) (q : ℕ) : isFree st q = true ↔ rd st q ≠ 1 ∧ rd st q ≠ 2 := by
  unfold isFree
  simp

/-! ### Row scans -/

/-- IN as a Boolean. -/
def inB (st : ByteArray) (q : ℕ) : Bool := rd st q == 1

theorem scanGo_par (st : ByteArray) : ∀ (l : List ℕ) (p : Bool) (k x : ℕ),
    (scanGo st l p k x).par = true ↔ (l.countP (inB st) + (if p then 1 else 0)) % 2 = 1
  | [], p, k, x => by cases p <;> simp [scanGo]
  | q :: l, p, k, x => by
    unfold scanGo
    simp only [List.countP_cons, inB]
    by_cases h1 : rd st q = 1
    · simp only [h1, beq_self_eq_true, if_true]
      rw [scanGo_par st l (!p) k x]
      cases p <;> simp [inB] <;> omega
    · have h1' : (rd st q == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, if_false, Nat.add_zero]
      split
      · rw [scanGo_par]
      · split <;> rw [scanGo_par]

theorem scanGo_nfree (st : ByteArray) : ∀ (l : List ℕ) (p : Bool) (k x : ℕ),
    (scanGo st l p k x).nfree = k + l.countP (isFree st)
  | [], p, k, x => by simp [scanGo]
  | q :: l, p, k, x => by
    unfold scanGo
    simp only [List.countP_cons]
    by_cases h1 : rd st q = 1
    · have hf : isFree st q = false := by simp [isFree, h1]
      simp only [h1, beq_self_eq_true, if_true, hf, Bool.false_eq_true, Nat.add_zero]
      exact scanGo_nfree st l (!p) k x
    · have h1' : (rd st q == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, if_false]
      by_cases h2 : rd st q = 2
      · have hf : isFree st q = false := by simp [isFree, h2]
        simp only [h2, beq_self_eq_true, if_true, hf, Bool.false_eq_true, Nat.add_zero]
        exact scanGo_nfree st l p k x
      · have h2' : (rd st q == 2) = false := by simpa using h2
        have hf : isFree st q = true := (isFree_iff st q).2 ⟨h1, h2⟩
        simp only [h2', Bool.false_eq_true, if_false, hf, if_true]
        split
        · rw [scanGo_nfree]; rename_i hk; simp at hk; omega
        · rw [scanGo_nfree]; omega

theorem scanGo_ff_keep (st : ByteArray) : ∀ (l : List ℕ) (p : Bool) (k x : ℕ), 0 < k →
    (scanGo st l p k x).ff = x
  | [], p, k, x, _ => by simp [scanGo]
  | q :: l, p, k, x, hk => by
    unfold scanGo
    dsimp only
    have hk0 : (k == 0) = false := by simp; omega
    simp only [hk0, Bool.false_eq_true, if_false]
    split
    · exact scanGo_ff_keep st l _ k x hk
    · split
      · exact scanGo_ff_keep st l _ k x hk
      · exact scanGo_ff_keep st l _ (k + 1) x (by omega)

theorem scanGo_ff (st : ByteArray) : ∀ (l : List ℕ) (p : Bool) (x : ℕ),
    0 < (scanGo st l p 0 x).nfree → (scanGo st l p 0 x).ff ∈ l ∧ isFree st (scanGo st l p 0 x).ff = true
  | [], p, x, h => by simp [scanGo] at h
  | q :: l, p, x, h => by
    unfold scanGo at h ⊢
    by_cases h1 : rd st q = 1
    · simp only [h1, beq_self_eq_true, if_true] at h ⊢
      obtain ⟨a, b⟩ := scanGo_ff st l (!p) x h
      exact ⟨List.mem_cons_of_mem q a, b⟩
    · have h1' : (rd st q == 1) = false := by simpa using h1
      simp only [h1', Bool.false_eq_true, if_false] at h ⊢
      by_cases h2 : rd st q = 2
      · simp only [h2, beq_self_eq_true, if_true] at h ⊢
        obtain ⟨a, b⟩ := scanGo_ff st l p x h
        exact ⟨List.mem_cons_of_mem q a, b⟩
      · have h2' : (rd st q == 2) = false := by simpa using h2
        simp only [h2', Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
        rw [scanGo_ff_keep st l p 1 q (by decide)]
        exact ⟨List.mem_cons_self, (isFree_iff st q).2 ⟨h1, h2⟩⟩

theorem scan_par (st : ByteArray) (l : List ℕ) :
    (scan st l).par = true ↔ l.countP (inB st) % 2 = 1 := by
  unfold scan
  rw [scanGo_par]
  simp

theorem scan_nfree (st : ByteArray) (l : List ℕ) : (scan st l).nfree = l.countP (isFree st) := by
  unfold scan
  rw [scanGo_nfree, Nat.zero_add]

theorem scan_ff (st : ByteArray) (l : List ℕ) (h : 0 < (scan st l).nfree) :
    (scan st l).ff ∈ l ∧ isFree st (scan st l).ff = true :=
  scanGo_ff st l false 0 h

end QEDVerify.Check23
