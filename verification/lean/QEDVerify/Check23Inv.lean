/-
Soundness of `check23`, part 2: the invariant of the search and the row rules.
-/
import QEDVerify.Check23Base

namespace QEDVerify.Check23

/-- The state agrees with the support `Us`: IN qubits lie in `Us`, OUT qubits do not. -/
def Cons (Us : Finset ℕ) (st : ByteArray) : Prop :=
  (∀ q, rd st q = 1 → q ∈ Us) ∧ (∀ q, rd st q = 2 → q ∉ Us)

/-- The IN qubits. -/
def INs (st : ByteArray) : Finset ℕ := (Finset.range st.size).filter fun q => rd st q = 1

/-- The FREE qubits of `Us`. -/
def FU (Us : Finset ℕ) (st : ByteArray) : Finset ℕ := Us.filter fun q => isFree st q = true

/-- The invariant of a search state. -/
structure Inv (Us : Finset ℕ) (n : ℕ) (st : ByteArray) (w : ℕ) : Prop where
  size : st.size = n
  cons : Cons Us st
  wle : w ≤ (INs st).card

theorem mem_INs {st : ByteArray} {q : ℕ} : q ∈ INs st ↔ rd st q = 1 := by
  unfold INs
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hq
    rw [rd_of_ge (by omega)] at h
    exact absurd h (by decide)

theorem INs_sub {Us : Finset ℕ} {st : ByteArray} (h : Cons Us st) : INs st ⊆ Us :=
  fun q hq => h.1 q (mem_INs.1 hq)

/-- IN and FREE qubits of `Us` are disjoint parts of `Us`. -/
theorem card_IN_FU {Us : Finset ℕ} {st : ByteArray} (h : Cons Us st) :
    (INs st).card + (FU Us st).card ≤ Us.card := by
  have hd : Disjoint (INs st) (FU Us st) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have := ((isFree_iff st q).1 (Finset.mem_filter.1 h2).2).1
    exact this (mem_INs.1 h1)
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro q hq
  rcases Finset.mem_union.1 hq with h1 | h2
  · exact INs_sub h h1
  · exact (Finset.mem_filter.1 h2).1

theorem succ_le_of_free {Us : Finset ℕ} {n : ℕ} {st : ByteArray} {w q : ℕ} (hI : Inv Us n st w)
    (hf : isFree st q = true) (hq : q ∈ Us) : w + 1 ≤ Us.card := by
  have h1 := card_IN_FU hI.cons
  have h2 : 0 < (FU Us st).card := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hq, hf⟩⟩
  have h3 := hI.wle
  omega

/-! ### Setting a FREE qubit -/

theorem INs_set_in {st : ByteArray} {q : ℕ} (hq : q < st.size) (hf : rd st q ≠ 1) :
    INs (st.set! q 1) = insert q (INs st) := by
  ext x
  rw [mem_INs, Finset.mem_insert, mem_INs, rd_set]
  by_cases hx : q = x
  · subst hx; simp [hq]
  · simp [hx, Ne.symm hx]

theorem INs_set_out {st : ByteArray} {q : ℕ} (hf : rd st q ≠ 1) :
    INs (st.set! q 2) = INs st := by
  ext x
  rw [mem_INs, mem_INs, rd_set]
  by_cases hx : q = x
  · subst hx
    by_cases hq : q < st.size
    · simp [hq, hf]
    · simp [hq]
  · simp [hx]

theorem inv_set_in {Us : Finset ℕ} {n : ℕ} {st : ByteArray} {w q : ℕ} (hI : Inv Us n st w)
    (hqn : q < n) (hf : isFree st q = true) (hq : q ∈ Us) : Inv Us n (st.set! q 1) (w + 1) := by
  have hf' := (isFree_iff st q).1 hf
  have hqs : q < st.size := by rw [hI.size]; exact hqn
  refine ⟨by rw [size_set]; exact hI.size, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [rd_set] at hx
    by_cases h : q = x ∧ q < st.size
    · rw [← h.1]; exact hq
    · rw [if_neg h] at hx; exact hI.cons.1 x hx
  · intro x hx
    rw [rd_set] at hx
    by_cases h : q = x ∧ q < st.size
    · rw [if_pos h] at hx; exact absurd hx (by decide)
    · rw [if_neg h] at hx; exact hI.cons.2 x hx
  · rw [INs_set_in hqs hf'.1, Finset.card_insert_of_notMem (fun h => hf'.1 (mem_INs.1 h))]
    exact Nat.succ_le_succ hI.wle

theorem inv_set_out {Us : Finset ℕ} {n : ℕ} {st : ByteArray} {w q : ℕ} (hI : Inv Us n st w)
    (hf : isFree st q = true) (hq : q ∉ Us) : Inv Us n (st.set! q 2) w := by
  have hf' := (isFree_iff st q).1 hf
  refine ⟨by rw [size_set]; exact hI.size, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [rd_set] at hx
    by_cases h : q = x ∧ q < st.size
    · rw [if_pos h] at hx; exact absurd hx (by decide)
    · rw [if_neg h] at hx; exact hI.cons.1 x hx
  · intro x hx
    rw [rd_set] at hx
    by_cases h : q = x ∧ q < st.size
    · rw [← h.1]; exact hq
    · rw [if_neg h] at hx; exact hI.cons.2 x hx
  · rw [INs_set_out hf'.1]
    exact hI.wle

/-! ### The row rules -/

/-- `Us` meets the row `l` (counted as a list) an even number of times. -/
def RowEven (Us : Finset ℕ) (l : List ℕ) : Prop := l.countP (fun q => decide (q ∈ Us)) % 2 = 0

theorem countP_U {Us : Finset ℕ} {st : ByteArray} (h : Cons Us st) : ∀ l : List ℕ,
    l.countP (fun q => decide (q ∈ Us)) =
      l.countP (inB st) + l.countP (fun q => isFree st q && decide (q ∈ Us))
  | [] => by simp
  | q :: l => by
    rw [List.countP_cons, List.countP_cons, List.countP_cons, countP_U h l]
    by_cases h1 : rd st q = 1
    · have hu := h.1 q h1
      have hf : isFree st q = false := by simp [isFree, h1]
      simp [inB, h1, hu, hf]
      omega
    · by_cases h2 : rd st q = 2
      · have hu := h.2 q h2
        have hf : isFree st q = false := by simp [isFree, h2]
        simp [inB, h1, hu, hf]
      · have hf : isFree st q = true := (isFree_iff st q).2 ⟨h1, h2⟩
        by_cases hu : q ∈ Us <;> simp [inB, h1, hf, hu] <;> omega

theorem countP_split (p r : ℕ → Bool) : ∀ l : List ℕ,
    l.countP p = l.countP (fun q => p q && r q) + l.countP (fun q => p q && !r q)
  | [] => by simp
  | q :: l => by
    rw [List.countP_cons, List.countP_cons, List.countP_cons, countP_split p r l]
    cases p q <;> cases r q <;> simp <;> omega

theorem row_odd {Us : Finset ℕ} {st : ByteArray} {l : List ℕ} (h : Cons Us st) (he : RowEven Us l)
    (hp : (scan st l).par = true) : ∃ q ∈ l, isFree st q = true ∧ q ∈ Us := by
  have h1 := countP_U h l
  have h2 := (scan_par st l).1 hp
  unfold RowEven at he
  have h3 : 0 < l.countP (fun q => isFree st q && decide (q ∈ Us)) := by omega
  obtain ⟨q, hq, hq'⟩ := List.countP_pos_iff.1 h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
  exact ⟨q, hq, hq'⟩

theorem row_conflict {Us : Finset ℕ} {st : ByteArray} {l : List ℕ} (h : Cons Us st)
    (he : RowEven Us l) (hp : (scan st l).par = true) (h0 : (scan st l).nfree = 0) : False := by
  obtain ⟨q, hq, hf, -⟩ := row_odd h he hp
  rw [scan_nfree] at h0
  have : 0 < l.countP (isFree st) := List.countP_pos_iff.2 ⟨q, hq, hf⟩
  omega

theorem row_odd_one {Us : Finset ℕ} {st : ByteArray} {l : List ℕ} (h : Cons Us st)
    (he : RowEven Us l) (hp : (scan st l).par = true) (h1 : (scan st l).nfree = 1) :
    (scan st l).ff ∈ Us := by
  have hff := scan_ff st l (by omega)
  have c1 := countP_U h l
  have c2 := (scan_par st l).1 hp
  have c3 := countP_split (isFree st) (fun q => decide (q ∈ Us)) l
  rw [scan_nfree] at h1
  unfold RowEven at he
  have c4 : l.countP (fun q => isFree st q && !decide (q ∈ Us)) = 0 := by omega
  by_contra hn
  have := (List.countP_eq_zero.1 c4) _ hff.1
  simp [hff.2, hn] at this

theorem row_even_one {Us : Finset ℕ} {st : ByteArray} {l : List ℕ} (h : Cons Us st)
    (he : RowEven Us l) (hp : (scan st l).par = false) (h1 : (scan st l).nfree = 1) :
    (scan st l).ff ∉ Us := by
  have hff := scan_ff st l (by omega)
  have c1 := countP_U h l
  have c2 : ¬ l.countP (inB st) % 2 = 1 := fun h' => by
    rw [← scan_par] at h'; rw [hp] at h'; exact Bool.false_ne_true h'
  have c3 := countP_split (isFree st) (fun q => decide (q ∈ Us)) l
  rw [scan_nfree] at h1
  unfold RowEven at he
  have c4 : l.countP (fun q => isFree st q && decide (q ∈ Us)) = 0 := by omega
  intro hn
  have := (List.countP_eq_zero.1 c4) _ hff.1
  simp [hff.2, hn] at this

end QEDVerify.Check23
