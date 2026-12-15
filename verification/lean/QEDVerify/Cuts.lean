/-
Parity rules.

A "check" for a sector is any vector `r` orthogonal to every zero-syndrome operator
(`IsCheck K r`).  Rows of the syndrome matrix are checks, and so is every sum of rows —
this is why the searches may "XOR even rows" into a cut.

* `exists_new_qubit_of_odd_check` — an odd check needs one more qubit.
* `exists_first_candidate` — branching on the first included candidate and forbidding the
  earlier siblings covers every case exactly once.
* `card_add_card_le_wt_of_disjoint_odd_cuts` — `k` odd cuts whose remaining supports are
  pairwise disjoint cost `k` further qubits.
* `even_wt_of_ones_check` — if the all-ones vector is a check (a covering class, or odd
  column degree), every zero-syndrome operator has even weight.
-/
import QEDVerify.Basic

namespace QEDVerify

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The standard bilinear form. -/
def dot (r v : Q → ZMod 2) : ZMod 2 := ∑ q, r q * v q

/-- `r` is a check for `K`: it is orthogonal to every element of `K`. -/
def IsCheck (K : Submodule (ZMod 2) (Q → ZMod 2)) (r : Q → ZMod 2) : Prop :=
  ∀ w ∈ K, dot r w = 0

theorem dot_add_left (r r' v : Q → ZMod 2) : dot (r + r') v = dot r v + dot r' v := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- Sums of checks are checks. -/
theorem IsCheck.add {K : Submodule (ZMod 2) (Q → ZMod 2)} {r r' : Q → ZMod 2}
    (hr : IsCheck K r) (hr' : IsCheck K r') : IsCheck K (r + r') := by
  intro w hw
  rw [dot_add_left, hr w hw, hr' w hw, add_zero]

theorem dot_indicator (s : Finset Q) (v : Q → ZMod 2) : dot (indicator s) v = parityOn s v := by
  unfold dot indicator parityOn
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun q => q ∈ s)]
  have h1 : ∑ q ∈ univ.filter (fun q => q ∈ s), (if q ∈ s then (1 : ZMod 2) else 0) * v q
      = ∑ q ∈ s, v q := by
    have : univ.filter (fun q => q ∈ s) = s := by ext q; simp
    rw [this]
    exact Finset.sum_congr rfl (fun q hq => by simp [hq])
  have h2 : ∑ q ∈ univ.filter (fun q => ¬ q ∈ s), (if q ∈ s then (1 : ZMod 2) else 0) * v q
      = 0 :=
    Finset.sum_eq_zero (fun q hq => by simp [(Finset.mem_filter.1 hq).2])
  rw [h1, h2, add_zero]

/-- Every row of the syndrome matrix is a check for its kernel. -/
theorem isCheck_indicator_kerOf {ι : Type*} (H : ι → Finset Q) (i : ι) :
    IsCheck (kerOf H) (indicator (H i)) := by
  intro w hw
  rw [dot_indicator]
  exact hw i

/-- **Odd check.**  Let `v` have zero syndrome and let `P ⊆ supp v` be the part chosen so
far.  If the check `r` has odd weight on `P`, then `v` contains a qubit of `r` outside
`P`. -/
theorem exists_new_qubit_of_odd_check {K : Submodule (ZMod 2) (Q → ZMod 2)}
    {v r : Q → ZMod 2} (hv : v ∈ K) (hr : IsCheck K r) {P : Finset Q} (hP : P ⊆ supp v)
    (hodd : ∑ q ∈ P, r q = 1) : ∃ q, q ∉ P ∧ r q ≠ 0 ∧ v q ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have h0 : dot r v = 0 := hr v hv
  have hsplit : dot r v = ∑ q ∈ P, r q * v q + ∑ q ∈ Pᶜ, r q * v q := by
    unfold dot
    exact (Finset.sum_add_sum_compl P _).symm
  have h1 : ∑ q ∈ P, r q * v q = 1 := by
    rw [← hodd]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have : v q = 1 := zmod2_ne_zero.1 (mem_supp.1 (hP hq))
    rw [this, mul_one]
  have h2 : ∑ q ∈ Pᶜ, r q * v q = 0 := by
    refine Finset.sum_eq_zero (fun q hq => ?_)
    have hqP : q ∉ P := Finset.mem_compl.1 hq
    by_cases hrq : r q = 0
    · rw [hrq, zero_mul]
    · rw [hcon q hqP hrq, mul_zero]
  rw [hsplit, h1, h2, add_zero] at h0
  exact one_ne_zero h0

/-- **Branching with sibling exclusion.**  If `v` contains some element of the candidate
list `cands`, there is a unique split `cands = before ++ q :: after` with `q ∈ v` and no
element of `before` in `v`.  So the branches "take the `i`-th candidate and forbid
candidates `0 … i-1`" cover every case, each exactly once. -/
theorem exists_first_candidate (v : Q → ZMod 2) (cands : List Q)
    (h : ∃ q ∈ cands, v q ≠ 0) :
    ∃ before q after, cands = before ++ q :: after ∧ v q ≠ 0 ∧ ∀ x ∈ before, v x = 0 := by
  induction cands with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : v a ≠ 0
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · have ha' : v a = 0 := not_not.1 ha
      have ht : ∃ q ∈ t, v q ≠ 0 := by
        obtain ⟨q, hq, hvq⟩ := h
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact absurd hvq ha
        · exact ⟨q, hq', hvq⟩
      obtain ⟨b, q, af, hsplit, hq, hb⟩ := ih ht
      refine ⟨a :: b, q, af, by rw [hsplit]; rfl, hq, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha'
      · exact hb x hx'

/-- **Disjoint odd cuts.**  Let `v` have zero syndrome, `P ⊆ supp v` the part chosen so
far and `E` a set of qubits known not to be in `v` (forbidden siblings, blocked columns).
Suppose the checks `r i` (`i : ι`) are each odd on `P`, and outside `P ∪ E` their supports
are pairwise disjoint.  Then `v` has at least `|ι|` qubits outside `P`:
`|P| + |ι| ≤ wt v`. -/
theorem card_add_card_le_wt_of_disjoint_odd_cuts {K : Submodule (ZMod 2) (Q → ZMod 2)}
    {v : Q → ZMod 2} (hv : v ∈ K) {ι : Type*} [Fintype ι] (r : ι → Q → ZMod 2)
    (hr : ∀ i, IsCheck K (r i)) {P E : Finset Q} (hP : P ⊆ supp v)
    (hE : ∀ q ∈ E, v q = 0) (hodd : ∀ i, ∑ q ∈ P, r i q = 1)
    (hdisj : ∀ i j, i ≠ j → ∀ q, q ∉ P → q ∉ E → r i q ≠ 0 → r j q = 0) :
    P.card + Fintype.card ι ≤ wt v := by
  classical
  choose f hfP hfr hfv using fun i => exists_new_qubit_of_odd_check hv (hr i) hP (hodd i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hE' : f i ∉ E := fun h => hfv i (hE _ h)
    have := hdisj i j hne (f i) (hfP i) hE' (hfr i)
    rw [hij] at this
    exact hfr j this
  have himg : (Finset.univ.image f).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hdis : Disjoint P (Finset.univ.image f) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq'
    exact hfP i hq
  have hsub : P ∪ Finset.univ.image f ⊆ supp v := by
    intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · exact hP h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact mem_supp.2 (hfv i)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, himg] at this
  exact this

/-- The sum of the entries of a binary vector is its weight modulo 2. -/
theorem sum_eq_wt (v : Q → ZMod 2) : ∑ q, v q = (wt v : ZMod 2) := by
  have h1 : ∑ q, v q = ∑ q ∈ supp v, v q := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    by_contra h
    exact hq (mem_supp.2 h)
  have h2 : ∑ q ∈ supp v, v q = ∑ _q ∈ supp v, (1 : ZMod 2) :=
    Finset.sum_congr rfl (fun q hq => zmod2_ne_zero.1 (mem_supp.1 hq))
  rw [h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- **Even weight.**  If the all-ones vector is a check — for instance because one class of
pairwise disjoint checks covers every qubit once, or because every qubit lies in an odd
number of checks — then every zero-syndrome operator has even weight. -/
theorem even_wt_of_ones_check {K : Submodule (ZMod 2) (Q → ZMod 2)}
    (hones : IsCheck K (fun _ => 1)) {v : Q → ZMod 2} (hv : v ∈ K) : Even (wt v) := by
  have h := hones v hv
  unfold dot at h
  simp only [one_mul] at h
  rw [sum_eq_wt] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- With even weights, excluding all logicals through an even `W` gives `d ≥ W + 2`. -/
theorem Sector.Excluded.succ_of_even {C : Sector Q} {W : ℕ} (hW : Even W)
    (hex : C.Excluded W) (hones : IsCheck C.K (fun _ => 1)) : C.Excluded (W + 1) := by
  intro v hv
  have h1 := hex v hv
  have h2 := even_wt_of_ones_check hones hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify
