import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-- Does check `r` (a list of qubits) meet the set `S` an odd number of times? -/
def isOdd (S : Finset ℕ) (r : List ℕ) : Bool := (r.filter (· ∈ S)).length % 2 == 1

/-- `true` = no zero-syndrome set contains `S` and has at most `k` further qubits. -/
def search (H : List (List ℕ)) : ℕ → Finset ℕ → Bool
  | 0,     S => (H.find? (isOdd S)).isSome
  | k + 1, S =>
    match H.find? (isOdd S) with
    | none   => false                                   -- `S` violates no check: something found
    | some r => r.all fun q => q ∈ S || search H k (insert q S)

/-- Start the search from every qubit. -/
def checkAll (H : List (List ℕ)) (n W : ℕ) : Bool :=
  (List.range n).all fun q => search H (W - 1) {q}

/-- The pruning rule, as a lemma: an odd check needs a new qubit, and that qubit is one of its own. -/
theorem needs_new_qubit (S v : Finset ℕ) (r : List ℕ) (hSv : S ⊆ v)
    (hS : isOdd S r = true) (hv : isOdd v r = false) : ∃ q ∈ r, q ∈ v ∧ q ∉ S := by
  by_contra h
  push Not at h
  have : r.filter (· ∈ v) = r.filter (· ∈ S) := by
    apply List.filter_congr
    intro q hq
    simp only [decide_eq_decide]
    exact ⟨fun hqv => h q hq hqv, fun hqS => hSv hqS⟩
  simp [isOdd, this] at hS hv
  omega

theorem search_sound (H : List (List ℕ)) (v : Finset ℕ) (hv : ∀ r ∈ H, isOdd v r = false) :
    ∀ (k : ℕ) (S : Finset ℕ), S ⊆ v → search H k S = true → S.card + k < v.card := by
  intro k
  induction k with
  | zero =>
    intro S hSv h
    simp only [search] at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨q, -, hqv, hqS⟩ := needs_new_qubit S v r hSv (List.find?_some hr) (hv r (List.mem_of_find?_eq_some hr))
    exact Finset.card_lt_card ⟨hSv, fun hh => hqS (hh hqv)⟩
  | succ k ih =>
    intro S hSv h
    simp only [search] at h
    split at h
    · simp at h
    · rename_i r hr
      obtain ⟨q, hqr, hqv, hqS⟩ := needs_new_qubit S v r hSv (List.find?_some hr) (hv r (List.mem_of_find?_eq_some hr))
      have h1 := List.all_eq_true.1 h q hqr
      simp only [hqS, decide_false, Bool.false_or] at h1
      have h2 := ih (insert q S) (Finset.insert_subset hqv hSv) h1
      rw [Finset.card_insert_of_notMem hqS] at h2
      omega

/-- Soundness: if the program prints `true`, every nonempty zero-syndrome set has more than `W` qubits. -/
theorem checkAll_sound (H : List (List ℕ)) (n W : ℕ) (hrun : checkAll H n W = true) :
    ∀ v : Finset ℕ, v.Nonempty → (∀ q ∈ v, q < n) → (∀ r ∈ H, isOdd v r = false) → W < v.card := by
  intro v ⟨q, hq⟩ hn hv
  have h := List.all_eq_true.1 hrun q (List.mem_range.2 (hn q hq))
  have := search_sound H v hv (W - 1) {q} (Finset.singleton_subset_iff.2 hq) h
  rw [Finset.card_singleton] at this
  omega

#print axioms checkAll_sound

/-- Hamming code [7,4,3]. -/
def hamming : List (List ℕ) := [[0,2,4,6],[1,2,5,6],[3,4,5,6]]
#eval checkAll hamming 7 2
#eval checkAll hamming 7 3
/-- Ring of 12 bits: distance 12. -/
def ring : List (List ℕ) := (List.range 12).map fun i => [i, (i+1) % 12]
#eval checkAll ring 12 11
#eval checkAll ring 12 12

/-- Repetition code on 3 bits: distance 3, so a correct search must print `false` at W = 3. -/
def rep : List (List ℕ) := [[1,2],[0,2]]
#eval checkAll rep 3 2
#eval checkAll rep 3 3
