/-
code7 — Kasai pair-partition extension [[1270, 260]]. The rules of the polygon programs
(`proof.cpp`, `hash.cpp`, `repeat.cpp`) and the quota program (`quota.cpp`) have labels
C7-R1 … C7-R20 in `verification/rules/BY_CODE.md`.

This file proves the mathematical rules specific to code7. Line references `Q:n` and `P:n`
refer to `quota.cpp` and `repeat.cpp`, respectively, in `verification/rules/programs/code7/`.

Contents
* §1  C7-R15  the quota rotation as an exact cycle lemma (`IsQuotaOrigin.cycle_lemma`,
              `cycle_lemma_zmod`); application to translates (`exists_translate_anchored`)
* §2  C7-R16  anchor masks (`card_anchorMasks`, `anchor_mem_anchorMasks`), zero-quota rows;
      C7-R17  charged pairs and saturated prefixes (`charged_prefix_le`, `saturated_prefix`)
* §3  C7-R5   flip bans for a partial support (`flip_ban`); composition with the
              translation (`exists_lexMin_anchored`, `code7_exists_lexMin_anchored`)
* §4  C7-R8, R9, R11–R13  class bound, savings bound, cuts as sums of rows; the list of
              `clean` (`clean_isOddCut`); peeling gives a cut (`erasureCut_sound`)
* §5  C7-R14  labels (`labels_annihilate`, `label_identity`), the test `fewExtra`
              (`fewExtra_sound`, `fewExtra_unsound_three`), `peeling_dichotomy`
* §6  C7-R7   the row-space test (`nontrivial_iff_notMem_span`)
* §7  C7-R1 (Moore thresholds), R4 (root choice), R18, R19, R20
* §8  C7-R3   the recursion `polygons` records every polygon (`polygon_emitted`), for a
              given vertex filter
No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound` (see the end).
-/
import QEDVerify

-- Instance arguments of a section that a particular lemma does not use are harmless here.
set_option linter.unusedSectionVars false

namespace QEDVerify.Code07

open Finset

/-! ## §1  C7-R15 — the quota rotation (cycle lemma)

The sequence `x` lists the pair counts of the `m = 127` primary rows in step order
(`x j = |L ∩ r_{56 j}| / 2`), extended periodically to all of `ℕ`.  -/

/-- Prefix sums `S j = x 0 + ⋯ + x (j - 1)`. -/
def prefixSum (x : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, x i

/-- `D j = m · S j − k · j` with `k = S m` the total: the quantity
`m*prefixPairs-totalPairs*time` of the program comment at Q:126. -/
def excess (x : ℕ → ℕ) (m : ℕ) (j : ℕ) : ℤ :=
  (m : ℤ) * (prefixSum x j : ℤ) - (prefixSum x m : ℤ) * (j : ℤ)

theorem prefixSum_succ (x : ℕ → ℕ) (j : ℕ) : prefixSum x (j + 1) = prefixSum x j + x j := by
  unfold prefixSum
  rw [Finset.sum_range_succ]

theorem prefixSum_add_period {x : ℕ → ℕ} {m : ℕ} (hper : ∀ i, x (i + m) = x i) (j : ℕ) :
    prefixSum x (j + m) = prefixSum x j + prefixSum x m := by
  unfold prefixSum
  have h := Finset.sum_range_add x m j
  have h2 : ∑ i ∈ range j, x (m + i) = ∑ i ∈ range j, x i :=
    Finset.sum_congr rfl (fun i _ => by rw [add_comm m i, hper])
  rw [add_comm j m, h, h2, add_comm]

/-- `D` has period `m`. -/
theorem excess_add_period {x : ℕ → ℕ} {m : ℕ} (hper : ∀ i, x (i + m) = x i) (j : ℕ) :
    excess x m (j + m) = excess x m j := by
  unfold excess
  rw [prefixSum_add_period hper]
  push_cast
  ring

theorem sum_Icc_one_shift (x : ℕ → ℕ) (r j : ℕ) :
    ∑ i ∈ Icc 1 j, x (r + i) = ∑ i ∈ range j, x (r + 1 + i) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    have : r + 1 + n = r + (n + 1) := by omega
    rw [this]

/-- **The rotation of C7-R15, with the reviewer's reading of the ties.**  `r` is the *last
row of a maximising prefix*: the prefix `x 0, …, x r` (length `r + 1 ∈ {1, …, m}`) maximises
`D` among the prefix lengths `1, …, m`.  Any maximiser is allowed; nothing is assumed about
which one is taken when several exist. -/
def IsQuotaOrigin (x : ℕ → ℕ) (m r : ℕ) : Prop :=
  r < m ∧ ∀ i, 1 ≤ i → i ≤ m → excess x m i ≤ excess x m (r + 1)

/-- A quota origin exists (a maximum over the finite set `{1, …, m}`). -/
theorem exists_isQuotaOrigin (x : ℕ → ℕ) {m : ℕ} (hm : 0 < m) : ∃ r, IsQuotaOrigin x m r := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 m) (excess x m)
    ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, hm⟩⟩
  rw [Finset.mem_Icc] at hj
  refine ⟨j - 1, by omega, fun i hi1 hi2 => ?_⟩
  have : j - 1 + 1 = j := by omega
  rw [this]
  exact hmax i (Finset.mem_Icc.2 ⟨hi1, hi2⟩)

/-- By periodicity the maximum over `{1, …, m}` is a maximum over all prefix lengths. -/
theorem IsQuotaOrigin.excess_le {x : ℕ → ℕ} {m r : ℕ} (hper : ∀ i, x (i + m) = x i)
    (h : IsQuotaOrigin x m r) (n : ℕ) : excess x m n ≤ excess x m (r + 1) := by
  have hm : 0 < m := by have := h.1; omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : excess x m 0 = excess x m m := by
        have := excess_add_period hper 0
        rw [zero_add] at this
        exact this.symm
      rw [h0]
      exact h.2 m hm (le_refl m)
    · by_cases hnm : n ≤ m
      · exact h.2 n (by omega) hnm
      · have h1 : n = (n - m) + m := by omega
        rw [h1, excess_add_period hper]
        exact ih (n - m) (by omega)

/-- **C7-R15, cycle lemma (exact form).**  Let `x` have period `m` and total
`k = x 0 + ⋯ + x (m-1) ≥ 1`, and let `r` be the last row of a maximising prefix
(`IsQuotaOrigin`).  Then the origin row is occupied, `x r ≥ 1`, and every block of `j` rows
strictly after the origin satisfies `m · (x (r+1) + ⋯ + x (r+j)) ≤ k · j`.

The reviewer states the prefix inequality for `1 ≤ j ≤ m − 1`; it holds for every `j`
(for `j ≥ m` by periodicity), which is what is proved.  The program performs no rotation:
this is the WLOG behind its roots (row 0 occupied, Q:79–86) and its `level[]` table
(Q:123). -/
theorem IsQuotaOrigin.cycle_lemma {x : ℕ → ℕ} {m r : ℕ} (hper : ∀ i, x (i + m) = x i)
    (hk : 1 ≤ prefixSum x m) (h : IsQuotaOrigin x m r) :
    1 ≤ x r ∧ ∀ j, m * ∑ i ∈ Icc 1 j, x (r + i) ≤ prefixSum x m * j := by
  constructor
  · have h1 := h.excess_le hper r
    unfold excess at h1
    rw [prefixSum_succ] at h1
    push_cast at h1
    have h2 : (prefixSum x m : ℤ) ≤ (m : ℤ) * (x r : ℤ) := by linarith
    have h3 : prefixSum x m ≤ m * x r := by exact_mod_cast h2
    by_contra hx
    have hx0 : x r = 0 := by omega
    rw [hx0] at h3
    omega
  · intro j
    have h1 := h.excess_le hper (r + 1 + j)
    have hS : prefixSum x (r + 1 + j) = prefixSum x (r + 1) + ∑ i ∈ Icc 1 j, x (r + i) := by
      rw [sum_Icc_one_shift]
      unfold prefixSum
      rw [Finset.sum_range_add]
    unfold excess at h1
    rw [hS] at h1
    have h2 : (m : ℤ) * ((∑ i ∈ Icc 1 j, x (r + i) : ℕ) : ℤ) ≤ (prefixSum x m : ℤ) * (j : ℤ) := by
      push_cast at h1 ⊢
      linarith
    exact_mod_cast h2

/-- Quota form of the cycle lemma: with any `K ≥ k` ("using the larger cutoff pair count
for all weights"), the `j` rows after the origin hold at most `⌊K · j / m⌋` pairs — the
table `level[]` of Q:123. -/
theorem IsQuotaOrigin.quota {x : ℕ → ℕ} {m r : ℕ} (hper : ∀ i, x (i + m) = x i)
    (hk : 1 ≤ prefixSum x m) (h : IsQuotaOrigin x m r) {K : ℕ} (hK : prefixSum x m ≤ K)
    (j : ℕ) : ∑ i ∈ Icc 1 j, x (r + i) ≤ K * j / m := by
  have hm : 0 < m := by have := h.1; omega
  rw [Nat.le_div_iff_mul_le hm, mul_comm]
  exact le_trans ((h.cycle_lemma hper hk).2 j) (Nat.mul_le_mul_right j hK)

/-- **Why the other reading of "rotate just after a maximum" is wrong.**  The row that
*follows* a maximising prefix is empty whenever `k < m` (for code7: `k ≤ 16 < 127`).  So
taking that row as the origin — "origin = first row after the maximum, quotas including the
origin" — would give an empty origin row; the origin has to be the last row *of* the
maximising prefix. -/
theorem IsQuotaOrigin.next_eq_zero {x : ℕ → ℕ} {m r : ℕ} (hper : ∀ i, x (i + m) = x i)
    (hk : 1 ≤ prefixSum x m) (h : IsQuotaOrigin x m r) (hlt : prefixSum x m < m) :
    x (r + 1) = 0 := by
  have h1 := (h.cycle_lemma hper hk).2 1
  rw [Finset.Icc_self, Finset.sum_singleton, mul_one] at h1
  by_contra hx
  have h2 : m * 1 ≤ m * x (r + 1) := Nat.mul_le_mul_left m (by omega)
  omega

/-- The reviewer's remark on ties: if `gcd(m, k) = 1` the maximiser, hence the rotation, is
unique (code7: `m = 127` is prime and `1 ≤ k ≤ 16`).  No rule of the program uses this. -/
theorem IsQuotaOrigin.unique {x : ℕ → ℕ} {m r r' : ℕ} (hcop : Nat.Coprime m (prefixSum x m))
    (h : IsQuotaOrigin x m r) (h' : IsQuotaOrigin x m r') : r = r' := by
  have e1 := h.2 (r' + 1) (by omega) (by have := h'.1; omega)
  have e2 := h'.2 (r + 1) (by omega) (by have := h.1; omega)
  have e : excess x m (r + 1) = excess x m (r' + 1) := le_antisymm e2 e1
  unfold excess at e
  have hdvd : (m : ℤ) ∣ (prefixSum x m : ℤ) * (((r : ℤ) + 1) - ((r' : ℤ) + 1)) := by
    refine ⟨(prefixSum x (r + 1) : ℤ) - (prefixSum x (r' + 1) : ℤ), ?_⟩
    push_cast at e
    linarith
  have hd2 : (m : ℤ) ∣ ((r : ℤ) + 1) - ((r' : ℤ) + 1) :=
    (Nat.isCoprime_iff_coprime.2 hcop).dvd_of_dvd_mul_left hdvd
  have hlt : |((r : ℤ) + 1) - ((r' : ℤ) + 1)| < (m : ℤ) := by
    have := h.1; have := h'.1
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd2 hlt
  omega

theorem natCast_add_self {m : ℕ} (i : ℕ) : ((i + m : ℕ) : ZMod m) = (i : ZMod m) := by
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

theorem sum_range_natCast {m : ℕ} [NeZero m] (x : ZMod m → ℕ) :
    ∑ i ∈ range m, x (i : ZMod m) = ∑ t, x t := by
  symm
  refine Finset.sum_bij (fun t _ => t.val) (fun t _ => Finset.mem_range.2 (ZMod.val_lt t))
    (fun a _ b _ h => ZMod.val_injective m h)
    (fun i hi => ⟨(i : ZMod m), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)⟩)
    (fun t _ => by rw [ZMod.natCast_zmod_val])

/-- **C7-R15 on a cyclic sequence, for a given maximiser.**  `x : ZMod m → ℕ` are the pair
counts of the primary rows in step order.  For every last row `r` of a maximising prefix:
the origin is occupied and the rows `r + 1, …, r + j` hold at most `k · j / m` pairs. -/
theorem cycle_lemma_of_origin {m : ℕ} [NeZero m] (x : ZMod m → ℕ) (hk : 1 ≤ ∑ t, x t) {r : ℕ}
    (hr : IsQuotaOrigin (fun i : ℕ => x (i : ZMod m)) m r) :
    1 ≤ x (r : ZMod m) ∧
      ∀ j : ℕ, m * ∑ i ∈ Icc 1 j, x ((r : ZMod m) + (i : ZMod m)) ≤ (∑ t, x t) * j := by
  have hper : ∀ i : ℕ,
      (fun i : ℕ => x (i : ZMod m)) (i + m) = (fun i : ℕ => x (i : ZMod m)) i := by
    intro i
    simp only [natCast_add_self]
  have hsum : prefixSum (fun i : ℕ => x (i : ZMod m)) m = ∑ t, x t := sum_range_natCast x
  obtain ⟨h1, h2⟩ := hr.cycle_lemma hper (by rw [hsum]; exact hk)
  refine ⟨h1, fun j => ?_⟩
  have := h2 j
  rw [hsum] at this
  simpa only [Nat.cast_add] using this

/-- **C7-R15, cycle lemma** (the reviewer's statement, Lean target 4): for
`x : ZMod m → ℕ` with `k = Σ x ≥ 1` there is `r` with `x r ≥ 1` and
`m · (x (r+1) + ⋯ + x (r+j)) ≤ k · j` for every `j`. -/
theorem cycle_lemma_zmod {m : ℕ} [NeZero m] (x : ZMod m → ℕ) (hk : 1 ≤ ∑ t, x t) :
    ∃ r : ZMod m, 1 ≤ x r ∧
      ∀ j : ℕ, m * ∑ i ∈ Icc 1 j, x (r + (i : ZMod m)) ≤ (∑ t, x t) * j := by
  obtain ⟨r, hr⟩ := exists_isQuotaOrigin (fun i : ℕ => x (i : ZMod m)) (NeZero.pos m)
  exact ⟨(r : ZMod m), cycle_lemma_of_origin x hk hr⟩

/-! ### Application to the translates of a zero-syndrome vector

`time q` is the index of the primary row of the qubit `q` (`col[q][0]` in the program), so
the primary rows `r_t = {q | time q = t}` partition the qubits (S4).  `τ` is the translation;
S6 (checked at Q:365–370) is `time (τ q) = time q + 1`. -/

section Quota

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {m : ℕ}

/-- Number of elements of `s` in the primary row `t` (`slice[t]` in the program, `h_t` in
the catalogue). -/
def rowCount (time : Q → ZMod m) (s : Finset Q) (t : ZMod m) : ℕ :=
  (s.filter fun q => time q = t).card

/-- Occupancy `|L ∩ r_t|` of the primary row `t` by the vector `v`; the pair count is
`p_t = occ time v t / 2`. -/
def occ (time : Q → ZMod m) (v : Q → ZMod 2) (t : ZMod m) : ℕ := rowCount time (supp v) t

/-- The primary rows partition the qubits: the occupancies add up to the weight. -/
theorem sum_occ [NeZero m] (time : Q → ZMod m) (v : Q → ZMod 2) : ∑ t, occ time v t = wt v := by
  unfold occ rowCount wt
  exact (Finset.card_eq_sum_card_fiberwise (f := time) (s := supp v) (t := univ)
    (fun q _ => by simp)).symm

/-- Lean target 5 (`translate_pairs`): a permutation that advances the primary row index by
`a` shifts the occupancies by `a`. -/
theorem occ_permute {time : Q → ZMod m} {σ : Equiv.Perm Q} {a : ZMod m}
    (hσ : ∀ q, time (σ q) = time q + a) (v : Q → ZMod 2) (t : ZMod m) :
    occ time (permute σ v) t = occ time v (t - a) := by
  unfold occ rowCount
  have h : (supp (permute σ v)).filter (fun q => time q = t)
      = ((supp v).filter (fun q => time q = t - a)).map σ.toEmbedding := by
    ext q
    rw [Finset.mem_filter, supp_permute, Finset.mem_map_equiv, Finset.mem_map_equiv,
      Finset.mem_filter]
    have h1 := hσ (σ.symm q)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨h2, by rw [← h3]; ring⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h2, by rw [h3]; ring⟩
  rw [h, Finset.card_map]

theorem time_pow {time : Q → ZMod m} {τ : Equiv.Perm Q} (hτ : ∀ q, time (τ q) = time q + 1)
    (a : ℕ) (q : Q) : time ((τ ^ a) q) = time q + (a : ZMod m) := by
  induction a generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, hτ]
    push_cast
    ring

/-- **Normal position of the quota program** for the step `u` (`unitStep = 56`): the origin
row `r_0` is occupied, and for every `j` the rows at positions `1, …, j` (position `i` is
the primary row `u · i`) hold at most `k · j / m` pairs, `k = wt v / 2` the number of pairs
of `v` itself. -/
def Anchored (time : Q → ZMod m) (u : ZMod m) (v : Q → ZMod 2) : Prop :=
  2 ≤ occ time v 0 ∧
    ∀ j : ℕ, m * ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ wt v / 2 * j

/-- **C7-R15, application.**  Assume S6 (`time (τ q) = time q + 1`), a unit step `u`, and a
nonzero `v` meeting every primary row evenly (true for `v ∈ ker H` because the primary rows
are rows of `H`, see `even_occ_of_mem_kerOf`).  Then some translate `τ^a v` is anchored.
The unit hypothesis is what makes the step order a listing of *all* primary rows, so that
the pair counts in step order add up to `wt v / 2`. -/
theorem exists_translate_anchored [NeZero m] (time : Q → ZMod m) (τ : Equiv.Perm Q)
    (hτ : ∀ q, time (τ q) = time q + 1) (u : (ZMod m)ˣ) (v : Q → ZMod 2) (hv : v ≠ 0)
    (heven : ∀ t, Even (occ time v t)) :
    ∃ a : ℕ, Anchored time (u : ZMod m) (permute (τ ^ a) v) := by
  have h2 : 2 * ∑ t, occ time v t / 2 = wt v := by
    rw [Finset.mul_sum, ← sum_occ time v]
    exact Finset.sum_congr rfl (fun t _ => Nat.two_mul_div_two_of_even (heven t))
  have h1 : ∑ t, occ time v ((u : ZMod m) * t) / 2 = ∑ t, occ time v t / 2 :=
    Equiv.sum_comp (Units.mulLeft u) (fun t => occ time v t / 2)
  have hsum : ∑ t, occ time v ((u : ZMod m) * t) / 2 = wt v / 2 := by
    rw [h1]; omega
  have hwt : 1 ≤ wt v := by
    by_contra h
    exact hv (eq_zero_of_wt_eq_zero (by omega))
  have hk : 1 ≤ ∑ t, occ time v ((u : ZMod m) * t) / 2 := by
    rw [h1]; omega
  obtain ⟨r, hr1, hr2⟩ := cycle_lemma_zmod (fun t => occ time v ((u : ZMod m) * t) / 2) hk
  have hr1' : 1 ≤ occ time v ((u : ZMod m) * r) / 2 := hr1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ZMod m) = -((u : ZMod m) * r) :=
    ⟨_, ZMod.natCast_zmod_val _⟩
  have hσ : ∀ q, time ((τ ^ a) q) = time q + (-((u : ZMod m) * r)) := by
    intro q
    rw [time_pow hτ, ha]
  have hocc : ∀ t, occ time (permute (τ ^ a) v) t = occ time v (t + (u : ZMod m) * r) := by
    intro t
    rw [occ_permute hσ, sub_neg_eq_add]
  refine ⟨a, ?_, ?_⟩
  · rw [hocc, zero_add]
    have := Nat.two_mul_div_two_of_even (heven ((u : ZMod m) * r))
    omega
  · intro j
    rw [wt_permute]
    have h3 := hr2 j
    rw [hsum] at h3
    have h4 : ∑ i ∈ Icc 1 j, occ time (permute (τ ^ a) v) ((u : ZMod m) * (i : ZMod m)) / 2
        = ∑ i ∈ Icc 1 j, occ time v ((u : ZMod m) * (r + (i : ZMod m))) / 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hocc, mul_add, add_comm])
    rw [h4]
    exact h3

/-- The quotas of the program: an anchored `v` with at most `K` pairs has at most
`⌊K · j / m⌋` pairs in the rows at positions `1, …, j` (`level[]`, Q:123, with `K = W / 2`). -/
theorem Anchored.quota {time : Q → ZMod m} {u : ZMod m} {v : Q → ZMod 2}
    (h : Anchored time u v) (hm : 0 < m) {K : ℕ} (hK : wt v ≤ 2 * K) (j : ℕ) :
    ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ K * j / m := by
  rw [Nat.le_div_iff_mul_le hm, mul_comm]
  exact le_trans (h.2 j) (Nat.mul_le_mul_right j (by omega))

/-- Parity of a vector on a set is the parity of the size of the overlap. -/
theorem parityOn_eq_card (s : Finset Q) (v : Q → ZMod 2) :
    parityOn s v = (((s.filter fun q => v q ≠ 0).card : ℕ) : ZMod 2) := by
  unfold parityOn
  rw [← Finset.sum_filter_ne_zero]
  have h : ∑ q ∈ s.filter (fun q => v q ≠ 0), v q
      = ∑ _q ∈ s.filter (fun q => v q ≠ 0), (1 : ZMod 2) :=
    Finset.sum_congr rfl (fun q hq => zmod2_ne_zero.1 (Finset.mem_filter.1 hq).2)
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The evenness hypothesis of `exists_translate_anchored` holds for every zero-syndrome
vector as soon as each primary row `r_t = {q | time q = t}` is a row of the syndrome matrix
(S4: the rows of the class `C_0`). -/
theorem even_occ_of_mem_kerOf {ι : Type*} (row : ι → Finset Q) (time : Q → ZMod m)
    (prim : ZMod m → ι) (hprim : ∀ t, row (prim t) = univ.filter fun q => time q = t)
    {v : Q → ZMod 2} (hv : v ∈ kerOf row) (t : ZMod m) : Even (occ time v t) := by
  have h := hv (prim t)
  rw [parityOn_eq_card, hprim, ZMod.natCast_eq_zero_iff_even] at h
  have e : (univ.filter fun q => time q = t).filter (fun q => v q ≠ 0)
      = (supp v).filter fun q => time q = t := by
    unfold supp
    rw [Finset.filter_comm]
  rw [e] at h
  exact h

/-! ## §2  C7-R16 and C7-R17 — anchor masks, zero-quota rows, charged pairs -/

/-- `J_ℓ = ⌈(ℓ+1)·m/K⌉ − 1`: the last position whose quota is `≤ ℓ` (`cut`, Q:124 and
Q:136, in the integer form `((ℓ+1)*m+K-1)/K-1` used by the program). -/
def cutPos (K m l : ℕ) : ℕ := ((l + 1) * m + K - 1) / K - 1

/-- The program's two tables agree: position `j` has quota `⌊K·j/m⌋ ≤ ℓ` exactly when
`j ≤ J_ℓ` (`level[]` of Q:123 against `cut` of Q:124/136). -/
theorem quota_le_iff {K m : ℕ} (hK : 0 < K) (hm : 0 < m) (j l : ℕ) :
    K * j / m ≤ l ↔ j ≤ cutPos K m l := by
  unfold cutPos
  have h1 : K * j / m ≤ l ↔ K * j < (l + 1) * m := by
    rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul hm]
  have h2 : j + 1 ≤ ((l + 1) * m + K - 1) / K ↔ (j + 1) * K ≤ (l + 1) * m + K - 1 :=
    Nat.le_div_iff_mul_le hK
  have e1 : (j + 1) * K = K * j + K := by ring
  have e2 : (l + 1) * m = l * m + m := by ring
  have h3 : 1 ≤ ((l + 1) * m + K - 1) / K := by
    rw [Nat.le_div_iff_mul_le hK]
    omega
  rw [h1]
  constructor
  · intro h
    have := h2.2 (by omega)
    omega
  · intro h
    have := h2.1 (by omega)
    omega

/-- The rows at positions `1 ≤ j < ⌈m/K⌉` have quota `0` (root exclusions, Q:385). -/
theorem quota_eq_zero {K m j : ℕ} (hj : j < (m + K - 1) / K) : K * j / m = 0 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp
  · apply Nat.div_eq_of_lt
    have h2 : (j + 1) * K ≤ m + K - 1 := (Nat.le_div_iff_mul_le hK).1 hj
    have e1 : (j + 1) * K = K * j + K := by ring
    omega

theorem cutPos_le {K m l : ℕ} (hl : l + 1 ≤ K) : cutPos K m l ≤ m - 1 := by
  unfold cutPos
  have hK : 0 < K := by omega
  have h1 : ((l + 1) * m + K - 1) / K < m + 1 := by
    rw [Nat.div_lt_iff_lt_mul hK]
    have h2 : (l + 1) * m ≤ K * m := Nat.mul_le_mul_right m hl
    have e : (m + 1) * K = K * m + K := by ring
    omega
  omega

theorem zeroQuota_le {K m : ℕ} (hK : 0 < K) : (m + K - 1) / K ≤ m := by
  have h1 : (m + K - 1) / K < m + 1 := by
    rw [Nat.div_lt_iff_lt_mul hK]
    have e : (m + 1) * K = m * K + K := by ring
    have h2 : m * 1 ≤ m * K := Nat.mul_le_mul_left m hK
    omega
  omega

/-- The roots of the quota program (Q:79–86): the nonempty subsets of even size of the
origin row `r0`. -/
def anchorMasks (r0 : Finset Q) : Finset (Finset Q) :=
  r0.powerset.filter fun μ => μ.Nonempty ∧ Even μ.card

/-- **C7-R16, the count.**  An origin row of ten qubits has exactly 511 nonempty even
subsets (`C(10,2)+C(10,4)+C(10,6)+C(10,8)+C(10,10)`). -/
theorem card_anchorMasks {r0 : Finset Q} (h : r0.card = 10) : (anchorMasks r0).card = 511 := by
  unfold anchorMasks
  have hmaps : Set.MapsTo Finset.card
      (↑(r0.powerset.filter fun μ => μ.Nonempty ∧ Even μ.card) : Set (Finset Q))
      (↑({2, 4, 6, 8, 10} : Finset ℕ) : Set ℕ) := by
    intro μ hμ
    have hμ' := Finset.mem_filter.1 (Finset.mem_coe.1 hμ)
    have h1 : μ.card ≤ 10 := h ▸ Finset.card_le_card (Finset.mem_powerset.1 hμ'.1)
    have h2 : 0 < μ.card := Finset.card_pos.2 hμ'.2.1
    obtain ⟨c, hc⟩ := hμ'.2.2
    have : μ.card = 2 ∨ μ.card = 4 ∨ μ.card = 6 ∨ μ.card = 8 ∨ μ.card = 10 := by omega
    simpa using this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ ({2, 4, 6, 8, 10} : Finset ℕ),
      ((r0.powerset.filter fun μ => μ.Nonempty ∧ Even μ.card).filter
        fun μ => μ.card = b).card = Nat.choose 10 b := by
    intro b hb
    have hb' : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10 := by simpa using hb
    have e : (r0.powerset.filter fun μ => μ.Nonempty ∧ Even μ.card).filter
        (fun μ => μ.card = b) = Finset.powersetCard b r0 := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, Finset.card_pos.1 (by omega), ?_⟩, h2⟩
        rw [h2]
        rcases hb' with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [e, Finset.card_powersetCard, h]
  rw [Finset.sum_congr rfl hfib]
  decide

/-- **C7-R16, the case split is exhaustive.**  If the origin row is occupied and evenly
met (both hold for an anchored zero-syndrome vector), the anchor `L' ∩ r_0` is one of the
roots.  This is a case split over the value of the anchor, not a further WLOG. -/
theorem anchor_mem_anchorMasks {time : Q → ZMod m} {v : Q → ZMod 2}
    (h0 : 2 ≤ occ time v 0) (he : Even (occ time v 0)) :
    ((supp v).filter fun q => time q = 0) ∈ anchorMasks (univ.filter fun q => time q = 0) := by
  unfold anchorMasks
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.filter_subset_filter _ (Finset.subset_univ _), Finset.card_pos.1 ?_, he⟩
  have := h0
  unfold occ rowCount at this
  omega

/-- The program also requires `popcount(mask) ≤ W` (Q:84): the anchor is part of `v`. -/
theorem card_anchor_le {time : Q → ZMod m} {v : Q → ZMod 2} {W : ℕ} (hW : wt v ≤ W) :
    ((supp v).filter fun q => time q = 0).card ≤ W :=
  le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hW

/-- **C7-R16, zero-quota rows.**  If `v` satisfies the quotas with `K` (for positions
`1 ≤ j ≤ m − 1`), then `v` has no qubit in the rows at positions `1 ≤ j < ⌈m/K⌉`
(`(m+K-1)/K` in the program, Q:385): these are the rows banned at every root. -/
theorem zero_quota_row_empty {time : Q → ZMod m} {u : ZMod m} {v : Q → ZMod 2} {K : ℕ}
    (hquota : ∀ j, 1 ≤ j → j ≤ m - 1 →
      ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ K * j / m)
    (heven : ∀ t, Even (occ time v t)) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < (m + K - 1) / K)
    {q : Q} (hq : time q = u * (j : ZMod m)) : v q = 0 := by
  have hK : 0 < K := by
    by_contra h
    have h0 : K = 0 := by omega
    subst h0
    simp at hj2
  have hjm : j ≤ m - 1 := by
    have := zeroQuota_le (m := m) hK
    omega
  have h1 := hquota j hj1 hjm
  rw [quota_eq_zero hj2] at h1
  have h2 : occ time v (u * (j : ZMod m)) / 2 = 0 :=
    Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h1) j (Finset.mem_Icc.2 ⟨hj1, le_refl j⟩)
  have h3 : occ time v (u * (j : ZMod m)) = 0 := by
    obtain ⟨c, hc⟩ := heven (u * (j : ZMod m))
    omega
  by_contra hvq
  have h4 : q ∈ (supp v).filter (fun q => time q = u * (j : ZMod m)) :=
    Finset.mem_filter.2 ⟨mem_supp.2 hvq, hq⟩
  have h5 : (supp v).filter (fun q => time q = u * (j : ZMod m)) = ∅ := Finset.card_eq_zero.1 h3
  rw [h5] at h4
  exact absurd h4 (Finset.notMem_empty q)

/-- **C7-R17, one row.**  A partial row has already consumed `⌈h/2⌉` pairs: if `s ⊆ L'` has
`h` qubits in a primary row that `L'` meets evenly, that row holds at least `⌈h/2⌉` pairs of
`L'` (`charged`, Q:131). -/
theorem charged_le_pairs {time : Q → ZMod m} {s : Finset Q} {v : Q → ZMod 2}
    (hs : s ⊆ supp v) (t : ZMod m) (he : Even (occ time v t)) :
    (rowCount time s t + 1) / 2 ≤ occ time v t / 2 := by
  have h : rowCount time s t ≤ occ time v t :=
    Finset.card_le_card (Finset.filter_subset_filter _ hs)
  obtain ⟨c, hc⟩ := he
  omega

/-- **C7-R17, `N_ℓ ≤ ℓ`.**  Let `v` satisfy the quotas with `K`, `s ⊆ supp v`, and
`0 ≤ ℓ ≤ K − 1`.  The charged pairs `⌈h/2⌉` of the rows at positions `1, …, J_ℓ` add up to
at most `ℓ`; i.e. `slack[ℓ] = ℓ − N_ℓ` (Q:122, Q:134) never becomes negative. -/
theorem charged_prefix_le {time : Q → ZMod m} {u : ZMod m} {v : Q → ZMod 2} {K : ℕ}
    (hm : 0 < m)
    (hquota : ∀ j, 1 ≤ j → j ≤ m - 1 →
      ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ K * j / m)
    (heven : ∀ t, Even (occ time v t)) {s : Finset Q} (hs : s ⊆ supp v) {l : ℕ}
    (hl : l + 1 ≤ K) :
    ∑ i ∈ Icc 1 (cutPos K m l), (rowCount time s (u * (i : ZMod m)) + 1) / 2 ≤ l := by
  have hK : 0 < K := by omega
  rcases Nat.eq_zero_or_pos (cutPos K m l) with h0 | h0
  · rw [h0]; simp
  · calc ∑ i ∈ Icc 1 (cutPos K m l), (rowCount time s (u * (i : ZMod m)) + 1) / 2
        ≤ ∑ i ∈ Icc 1 (cutPos K m l), occ time v (u * (i : ZMod m)) / 2 :=
          Finset.sum_le_sum (fun i _ => charged_le_pairs hs _ (heven _))
      _ ≤ K * cutPos K m l / m := hquota _ h0 (cutPos_le hl)
      _ ≤ l := (quota_le_iff hK hm _ _).2 le_rfl

/-- **C7-R17, a saturated prefix is closed.**  If moreover `N_ℓ = ℓ` (given as `ℓ ≤ N_ℓ`;
`slack[ℓ] = 0`), then every row at a position `1 ≤ j ≤ J_ℓ` is met by `v` in exactly
`2⌈h/2⌉` qubits. -/
theorem saturated_prefix {time : Q → ZMod m} {u : ZMod m} {v : Q → ZMod 2} {K : ℕ}
    (hm : 0 < m)
    (hquota : ∀ j, 1 ≤ j → j ≤ m - 1 →
      ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ K * j / m)
    (heven : ∀ t, Even (occ time v t)) {s : Finset Q} (hs : s ⊆ supp v) {l : ℕ}
    (hl : l + 1 ≤ K)
    (hsat : l ≤ ∑ i ∈ Icc 1 (cutPos K m l), (rowCount time s (u * (i : ZMod m)) + 1) / 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ cutPos K m l) :
    occ time v (u * (j : ZMod m)) = 2 * ((rowCount time s (u * (j : ZMod m)) + 1) / 2) := by
  have hK : 0 < K := by omega
  have hle : ∀ i ∈ Icc 1 (cutPos K m l),
      (rowCount time s (u * (i : ZMod m)) + 1) / 2 ≤ occ time v (u * (i : ZMod m)) / 2 :=
    fun i _ => charged_le_pairs hs _ (heven _)
  have h1 : ∑ i ∈ Icc 1 (cutPos K m l), occ time v (u * (i : ZMod m)) / 2 ≤ l :=
    le_trans (hquota _ (by omega) (cutPos_le hl)) ((quota_le_iff hK hm _ _).2 le_rfl)
  have h2 := Finset.sum_le_sum hle
  have h3 := (Finset.sum_eq_sum_iff_of_le hle).1 (by omega) j (Finset.mem_Icc.2 ⟨hj1, hj2⟩)
  have h4 := Nat.two_mul_div_two_of_even (heven (u * (j : ZMod m)))
  omega

/-- **C7-R17, the ban.**  In a saturated prefix a row with an even number of selected
qubits receives no further qubit of `v`: every qubit of `v` in that row is already
selected.  This is the invariant maintained at Q:138–144 (ten bans on such a row). -/
theorem saturated_even_row_closed {time : Q → ZMod m} {u : ZMod m} {v : Q → ZMod 2} {K : ℕ}
    (hm : 0 < m)
    (hquota : ∀ j, 1 ≤ j → j ≤ m - 1 →
      ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ K * j / m)
    (heven : ∀ t, Even (occ time v t)) {s : Finset Q} (hs : s ⊆ supp v) {l : ℕ}
    (hl : l + 1 ≤ K)
    (hsat : l ≤ ∑ i ∈ Icc 1 (cutPos K m l), (rowCount time s (u * (i : ZMod m)) + 1) / 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ cutPos K m l)
    (hev : Even (rowCount time s (u * (j : ZMod m))))
    {q : Q} (hq : time q = u * (j : ZMod m)) (hvq : v q ≠ 0) : q ∈ s := by
  have h1 := saturated_prefix hm hquota heven hs hl hsat hj1 hj2
  have h2 : occ time v (u * (j : ZMod m)) ≤ rowCount time s (u * (j : ZMod m)) := by
    obtain ⟨c, hc⟩ := hev
    omega
  have h3 : s.filter (fun q => time q = u * (j : ZMod m))
      = (supp v).filter (fun q => time q = u * (j : ZMod m)) :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hs) h2
  have h4 : q ∈ (supp v).filter (fun q => time q = u * (j : ZMod m)) :=
    Finset.mem_filter.2 ⟨mem_supp.2 hvq, hq⟩
  rw [← h3] at h4
  exact (Finset.mem_filter.1 h4).1

/-- **C7-R17**, odd case: in a saturated prefix a row with an odd number of selected qubits
receives exactly one further qubit of `v`. -/
theorem saturated_odd_row {time : Q → ZMod m} {u : ZMod m} {v : Q → ZMod 2} {K : ℕ}
    (hm : 0 < m)
    (hquota : ∀ j, 1 ≤ j → j ≤ m - 1 →
      ∑ i ∈ Icc 1 j, occ time v (u * (i : ZMod m)) / 2 ≤ K * j / m)
    (heven : ∀ t, Even (occ time v t)) {s : Finset Q} (hs : s ⊆ supp v) {l : ℕ}
    (hl : l + 1 ≤ K)
    (hsat : l ≤ ∑ i ∈ Icc 1 (cutPos K m l), (rowCount time s (u * (i : ZMod m)) + 1) / 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ cutPos K m l)
    (hodd : Odd (rowCount time s (u * (j : ZMod m)))) :
    occ time v (u * (j : ZMod m)) = rowCount time s (u * (j : ZMod m)) + 1 := by
  have h1 := saturated_prefix hm hquota heven hs hl hsat hj1 hj2
  obtain ⟨c, hc⟩ := hodd
  omega

end Quota

/-! ## §3  C7-R5 — flip bans, and their compatibility with the translation -/

section Flip

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q}

open Sector

/-- **C7-R5 (a) for a partial overlap.**  Let `v` minimise (weight, weight on `B`) and let
`g` be a stabilizer.  Any set `T` known to lie in both `v` and `g` has at most half the
size of `g`; and if it has exactly half, then at most half of `g ∩ B` lies in `T`. -/
theorem flip_bound {B : Finset Q} {v g : Q → ZMod 2}
    (hv : C.IsCostMin (lexCost (blockWt B)) v) (hg : g ∈ C.S) {T : Finset Q}
    (hTv : T ⊆ supp v) (hTg : T ⊆ supp g) :
    2 * T.card ≤ wt g ∧ (2 * T.card = wt g → 2 * (T ∩ B).card ≤ blockWt B g) := by
  have hsub : T ⊆ supp v ∩ supp g := Finset.subset_inter hTv hTg
  have hcard := Finset.card_le_card hsub
  have hmaj := hv.isMinLogical.two_mul_inter_le hg
  refine ⟨by omega, fun htie => ?_⟩
  have hT : T = supp v ∩ supp g := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h := hv.block_tie hg (by rw [← hT]; exact htie)
  rw [← hT] at h
  exact h

/-- **C7-R5 (b), the ban (`blockRule`, Q:43–51 and Q:160–165).**  Let `s ⊆ supp v` be the
selected qubits and `x` a qubit of the stabilizer generator `g`.  If adding `x` to `s ∩ g`
gives more than half of `g`, or exactly half of `g` with more than half of `g ∩ B`, then
`x ∉ v`.  For code7: `wt g = 10`, `B` = fibres 0–4, i.e. the test
`k>5||(k==5&&2*h>stabHalf[i])`. -/
theorem flip_ban {B : Finset Q} {v g : Q → ZMod 2}
    (hv : C.IsCostMin (lexCost (blockWt B)) v) (hg : g ∈ C.S) {s : Finset Q}
    (hs : s ⊆ supp v) {x : Q} (hx : g x ≠ 0)
    (hbad : wt g < 2 * (insert x (s ∩ supp g)).card ∨
      (2 * (insert x (s ∩ supp g)).card = wt g ∧
        blockWt B g < 2 * (insert x (s ∩ supp g) ∩ B).card)) : v x = 0 := by
  by_contra hvx
  have hTv : insert x (s ∩ supp g) ⊆ supp v := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact mem_supp.2 hvx
    · exact hs (Finset.mem_inter.1 hq).1
  have hTg : insert x (s ∩ supp g) ⊆ supp g := by
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact mem_supp.2 hx
    · exact (Finset.mem_inter.1 hq).2
  obtain ⟨h1, h2⟩ := flip_bound hv hg hTv hTg
  rcases hbad with h | ⟨h, h'⟩
  · omega
  · have := h2 h
    omega

theorem permute_one (v : Q → ZMod 2) : permute (1 : Equiv.Perm Q) v = v := rfl

theorem permute_mul (σ ρ : Equiv.Perm Q) (v : Q → ZMod 2) :
    permute (σ * ρ) v = permute σ (permute ρ v) := rfl

theorem isAut_one (C : Sector Q) : C.IsAut 1 :=
  ⟨fun v => by rw [permute_one], fun v => by rw [permute_one]⟩

theorem isAut_mul {σ ρ : Equiv.Perm Q} (hσ : C.IsAut σ) (hρ : C.IsAut ρ) : C.IsAut (σ * ρ) :=
  ⟨fun v => by rw [permute_mul, hσ.K, hρ.K], fun v => by rw [permute_mul, hσ.S, hρ.S]⟩

/-- Powers of a symmetry are symmetries (S5 is checked for `τ` only). -/
theorem isAut_pow {σ : Equiv.Perm Q} (hσ : C.IsAut σ) (a : ℕ) : C.IsAut (σ ^ a) := by
  induction a with
  | zero => rw [pow_zero]; exact isAut_one C
  | succ n ih => rw [pow_succ]; exact isAut_mul ih hσ

theorem mem_block_pow {τ : Equiv.Perm Q} {B : Finset Q} (hB : ∀ q, τ q ∈ B ↔ q ∈ B) (a : ℕ)
    (q : Q) : (τ ^ a) q ∈ B ↔ q ∈ B := by
  induction a generalizing q with
  | zero => simp
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, hB]

/-- **C7-R5 (c) + C7-R15: the WLOG choices compose** (section 5 of the catalogue, for the
quota program).  Hypotheses and where the program gets them:
* `hAut` — `τ` preserves zero syndrome and the stabilizer space (S5, checked by `prep`);
* `hτ` — `τ` advances the primary row index (S6, checked at Q:365–370);
* `hB` — the tie-break block `B` (`specialHalf`, Q:26) is mapped to itself by `τ`
  (**not checked by the program**; holds because `m ∣ n/2`);
* `u` a unit — `unitStep` (Q:80; not asserted, the inverse search would not terminate);
* `heven` — every zero-syndrome vector meets every primary row evenly (S4).
Conclusion: if a logical of weight `≤ W` exists, there is one that is *simultaneously* a
lexicographic minimum of (weight, weight on `B`) — so the flip bans `flip_ban`, the
closed-subset rule and the majority rule apply to it — and anchored, so the quotas apply.
An instance of `Sector.exists_lexMin_normalized` with `blockWt_permute`. -/
theorem exists_lexMin_anchored {m : ℕ} [NeZero m] (time : Q → ZMod m) (τ : Equiv.Perm Q)
    (hτ : ∀ q, time (τ q) = time q + 1) (hAut : C.IsAut τ) (B : Finset Q)
    (hB : ∀ q, τ q ∈ B ↔ q ∈ B) (u : (ZMod m)ˣ)
    (heven : ∀ v ∈ C.K, ∀ t, Even (occ time v t)) {W : ℕ}
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsCostMin (lexCost (blockWt B)) v ∧ wt v ≤ W ∧ Anchored time (u : ZMod m) v := by
  obtain ⟨v, hv, hgood, hw⟩ := exists_lexMin_normalized (C := C) (blockWt B)
    {σ | ∃ a : ℕ, σ = τ ^ a}
    (by rintro σ ⟨a, rfl⟩; exact isAut_pow hAut a)
    (by rintro σ ⟨a, rfl⟩ x; exact blockWt_permute (mem_block_pow hB a) x)
    (Anchored time (u : ZMod m))
    (by
      intro v hv
      obtain ⟨a, ha⟩ := exists_translate_anchored time τ hτ u v hv.ne_zero (heven v hv.1)
      exact ⟨τ ^ a, ⟨a, rfl⟩, ha⟩)
    h
  exact ⟨v, hv, hw, hgood⟩

end Flip

/-! ### The code7 instance: fibres, translation, first half, step 56 -/

/-- Qubit `127 f + t` of code7 as the pair (fibre `f`, time `t`). -/
abbrev Qubit := Fin 10 × ZMod 127

/-- The translation `τ : (f, t) ↦ (f, t + 1)`. -/
def shift : Equiv.Perm Qubit := Equiv.prodCongr (Equiv.refl (Fin 10)) (Equiv.addRight 1)

/-- The tie-break half `{q < n/2}` = fibres 0–4 (`specialHalf`, Q:26; `n/2 = 635 = 5·127`). -/
def firstHalf : Finset Qubit := univ.filter fun q => q.1.val < 5

/-- The first half is translation-invariant: `τ` preserves fibres.  This is the hypothesis
`m ∣ n/2` of C7-R5 (c), which neither C++ program asserts. -/
theorem shift_mem_firstHalf (q : Qubit) : shift q ∈ firstHalf ↔ q ∈ firstHalf := by
  simp [shift, firstHalf]

/-- With the time coordinate as primary row index, S6 holds for the translation. -/
theorem snd_shift (q : Qubit) : (shift q).2 = q.2 + 1 := rfl

/-- `unitStep = 56` is a unit modulo 127 (inverse 93). -/
def step56 : (ZMod 127)ˣ := ⟨56, 93, by decide, by decide⟩

/-- **Composition theorem for code7 (quota program).**  For any sector on the 1270 qubits
of code7 that is invariant under the translation, with primary row index `time` advanced by
the translation and all primary rows evenly met by zero-syndrome vectors: if a logical of
weight `≤ W` exists, then some logical of weight `≤ W` is at once a lexicographic minimum of
(weight, weight on fibres 0–4) and anchored for the step 56. -/
theorem code7_exists_lexMin_anchored {C : Sector Qubit} (time : Qubit → ZMod 127)
    (hτ : ∀ q, time (shift q) = time q + 1) (hAut : C.IsAut shift)
    (heven : ∀ v ∈ C.K, ∀ t, Even (occ time v t)) {W : ℕ}
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v, C.IsCostMin (Sector.lexCost (Sector.blockWt firstHalf)) v ∧ wt v ≤ W ∧
      Anchored time (56 : ZMod 127) v :=
  exists_lexMin_anchored time shift hτ hAut firstHalf shift_mem_firstHalf step56 heven h

/-! ## §4  Rules at a search node (C7-R8, R9, R11–R14)

`row r` are the rows of the syndrome matrix `H`.  A node has selected qubits `P` (`s` in
the catalogue) and odd rows `O`.  The counting rules are stated for a *completion*
`A : Finset Q`, with exactly the property of `A` each of them needs; `completion_parity`
and `IsOddCut.odd_inter` show that `A = supp v \ P` has these properties for a target
`v ∈ ker H` with `P ⊆ supp v`. -/

section Node

variable {ι Q : Type*} [Fintype Q] [DecidableEq Q]

/-! ### Counting rules -/

/-- **C7-R11 and C7-R14 (i).**  `k` pairwise disjoint sets, each met by the completion `A`
and each contained in the charged set `D`, leave at most `|A| − k` elements of `A` outside
`D`:  `k + |A \ D| ≤ |A|`. -/
theorem card_add_card_sdiff_le {κ : Type*} (T : Finset κ) (U : κ → Finset Q)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (U i) (U j)) {D : Finset Q}
    (hUD : ∀ i ∈ T, U i ⊆ D) {A : Finset Q} (hhit : ∀ i ∈ T, (A ∩ U i).Nonempty) :
    T.card + (A \ D).card ≤ A.card := by
  have hpd : (↑T : Set κ).PairwiseDisjoint (fun i => A ∩ U i) := by
    intro i hi j hj hij
    exact (hdisj i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have h1 : T.card ≤ (T.biUnion fun i => A ∩ U i).card := by
    rw [Finset.card_biUnion hpd, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun i hi => Finset.one_le_card.2 (hhit i hi))
  have h2 : (T.biUnion fun i => A ∩ U i) ⊆ A ∩ D := by
    intro q hq
    obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.1 hq
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hqi).1, hUD i hi (Finset.mem_inter.1 hqi).2⟩
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_sdiff_add_card_inter A D
  omega

/-- **C7-R14 (i), as the program uses it** (`left - lb`, Q:307): with `k` packed cuts inside
`D` and `|A| ≤ left`, at most `left − k` elements of `A` lie outside `D`. -/
theorem outside_budget {κ : Type*} (T : Finset κ) (U : κ → Finset Q)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (U i) (U j)) {D : Finset Q}
    (hUD : ∀ i ∈ T, U i ⊆ D) {A : Finset Q} (hodd : ∀ i ∈ T, Odd (A ∩ U i).card) {left : ℕ}
    (hleft : A.card ≤ left) : (A \ D).card ≤ left - T.card := by
  have h := card_add_card_sdiff_le T U hdisj hUD (A := A)
    (fun i hi => Finset.card_pos.1 (hodd i hi).pos)
  omega

/-- **C7-R8, class-count bound.**  If the rows `T` are pairwise disjoint (odd rows of one
covering class; S4 gives more, namely that the class covers every qubit) and the completion
`A` meets each of them oddly, then `|A| ≥ |T|` (`counts[]`, Q:172 and Q:334). -/
theorem class_bound (row : ι → Finset Q) (T : Finset ι)
    (hdisj : ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → Disjoint (row r) (row r')) {A : Finset Q}
    (hodd : ∀ r ∈ T, Odd (A ∩ row r).card) : T.card ≤ A.card := by
  have h := card_add_card_sdiff_le T row hdisj (D := univ) (fun _ _ => Finset.subset_univ _)
    (A := A) (fun r hr => Finset.card_pos.1 (hodd r hr).pos)
  omega

/-- **C7-R9, shared-column savings bound.**  `O` are the odd rows, `E` the eligible qubits,
`hit q` the number of odd rows through `q`.  If no eligible qubit has `hit ≥ 3`, a set
`A ⊆ E` meeting every odd row has `|A| ≥ |O| − #{q ∈ E : hit q = 2}` (`firstShared`,
Q:314–326, test at Q:336). -/
theorem shared_savings (row : ι → Finset Q) (O : Finset ι) {A E : Finset Q} (hAE : A ⊆ E)
    (hhit : ∀ r ∈ O, (A ∩ row r).Nonempty)
    (hmax : ∀ q ∈ E, (O.filter fun r => q ∈ row r).card ≤ 2) :
    O.card ≤ A.card + (E.filter fun q => (O.filter fun r => q ∈ row r).card = 2).card := by
  have h1 : O.card ≤ ∑ r ∈ O, (A.filter fun q => q ∈ row r).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun r hr => ?_)
    rw [Finset.filter_mem_eq_inter]
    exact Finset.one_le_card.2 (hhit r hr)
  have h2 : ∑ r ∈ O, (A.filter fun q => q ∈ row r).card
      = ∑ q ∈ A, (O.filter fun r => q ∈ row r).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∑ q ∈ A, (O.filter fun r => q ∈ row r).card
      ≤ ∑ q ∈ A, (1 + if (O.filter fun r => q ∈ row r).card = 2 then 1 else 0) := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have := hmax q (hAE hq)
    split_ifs <;> omega
  have h4 : ∑ q ∈ A, (1 + if (O.filter fun r => q ∈ row r).card = 2 then 1 else 0)
      = A.card + (A.filter fun q => (O.filter fun r => q ∈ row r).card = 2).card := by
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter]
  have h5 : (A.filter fun q => (O.filter fun r => q ∈ row r).card = 2).card
      ≤ (E.filter fun q => (O.filter fun r => q ∈ row r).card = 2).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hAE)
  omega

/-! ### Odd cuts as GF(2)-combinations of rows -/

theorem dot_comm (r v : Q → ZMod 2) : dot r v = dot v r := by
  unfold dot
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

theorem dot_zero_left (v : Q → ZMod 2) : dot (0 : Q → ZMod 2) v = 0 := by
  simp [dot]

theorem dot_smul_left (a : ZMod 2) (r v : Q → ZMod 2) : dot (a • r) v = a * dot r v := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_indicator_right (r : Q → ZMod 2) (s : Finset Q) :
    dot r (indicator s) = ∑ q ∈ s, r q := by
  rw [dot_comm, dot_indicator]
  rfl

/-- Row certificates: the GF(2)-span of the pairs (row `r`, right-hand side `b r`).  A
member `(X, β)` is a sum `X` of rows together with the parity `β` of the right-hand sides
of the rows used (`b r = 1` for the odd rows of the node). -/
def rowCert (row : ι → Finset Q) (b : ι → ZMod 2) :
    Submodule (ZMod 2) ((Q → ZMod 2) × ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun r => (indicator (row r), b r))

theorem rowCert_row (row : ι → Finset Q) (b : ι → ZMod 2) (r : ι) :
    (indicator (row r), b r) ∈ rowCert row b :=
  Submodule.subset_span ⟨r, rfl⟩

/-- Lean target 12 (`xor_parity`): a vector `A` with parity `b r` on every row has parity
`β` on the sum `X` of rows of a certificate `(X, β)`. -/
theorem rowCert_dot {row : ι → Finset Q} {b : ι → ZMod 2} {p : (Q → ZMod 2) × ZMod 2}
    (hp : p ∈ rowCert row b) {A : Q → ZMod 2} (hA : ∀ r, parityOn (row r) A = b r) :
    dot p.1 A = p.2 := by
  unfold rowCert at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact (dot_indicator _ _).trans (hA r)
  | zero => exact dot_zero_left A
  | add x y _ _ hx hy =>
    rw [Prod.fst_add, Prod.snd_add, dot_add_left, hx, hy]
  | smul a x _ hx =>
    rw [Prod.smul_fst, Prod.smul_snd, dot_smul_left, hx, smul_eq_mul]

/-- Every element of the row space is a check for the kernel. -/
theorem isCheck_of_mem_rowSpace {row : ι → Finset Q} {X : Q → ZMod 2}
    (hX : X ∈ rowSpace row) : IsCheck (kerOf row) X := by
  unfold rowSpace at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact isCheck_indicator_kerOf row r
  | zero =>
    intro w _
    exact dot_zero_left w
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx =>
    intro w hw
    rw [dot_smul_left, hx w hw, mul_zero]

theorem fst_mem_rowSpace {row : ι → Finset Q} {b : ι → ZMod 2} {p : (Q → ZMod 2) × ZMod 2}
    (hp : p ∈ rowCert row b) : p.1 ∈ rowSpace row := by
  unfold rowCert at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact Submodule.subset_span ⟨r, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

/-- Right-hand side at a node with selected set `P`: `1` on the odd rows (`odd[]`). -/
def nodeRhs (row : ι → Finset Q) (P : Finset Q) (r : ι) : ZMod 2 :=
  parityOn (row r) (indicator P)

/-- An odd cut at the node with selected set `P`, in the form the shared library consumes
(`exists_new_qubit_of_odd_check`, `card_add_card_le_wt_of_disjoint_odd_cuts`): a check that
is odd on `P`. -/
structure IsOddCut (row : ι → Finset Q) (P : Finset Q) (X : Q → ZMod 2) : Prop where
  check : IsCheck (kerOf row) X
  odd : ∑ q ∈ P, X q = 1

/-- A sum of rows containing an odd number of odd rows is an odd cut. -/
theorem isOddCut_of_rowCert {row : ι → Finset Q} {P : Finset Q} {X : Q → ZMod 2}
    (h : (X, (1 : ZMod 2)) ∈ rowCert row (nodeRhs row P)) : IsOddCut row P X := by
  refine ⟨isCheck_of_mem_rowSpace (fst_mem_rowSpace h), ?_⟩
  have h1 := rowCert_dot h (A := indicator P) (fun r => rfl)
  rw [dot_indicator_right] at h1
  exact h1

/-- An odd cut forces a further qubit of the target on its support.  In particular, if all
its qubits outside `P` are banned (`X ∩ E = ∅`, the return value 10000 at Q:247, or
`opt == 0` at Q:290) the node has no completion. -/
theorem IsOddCut.exists_new {row : ι → Finset Q} {P : Finset Q} {X : Q → ZMod 2}
    (h : IsOddCut row P X) {v : Q → ZMod 2} (hv : v ∈ kerOf row) (hP : P ⊆ supp v) :
    ∃ q, q ∉ P ∧ X q ≠ 0 ∧ v q ≠ 0 :=
  exists_new_qubit_of_odd_check hv h.check hP h.odd

/-- For a target `v ∈ ker H` containing the selected set `P`, the completion
`A = supp v \ P` meets a row oddly exactly when `P` does: `|A ∩ r| ≡ [r ∈ O] (mod 2)`. -/
theorem completion_parity {row : ι → Finset Q} {v : Q → ZMod 2} (hv : v ∈ kerOf row)
    {P : Finset Q} (hP : P ⊆ supp v) (r : ι) :
    Odd ((supp v \ P) ∩ row r).card ↔ Odd (P ∩ row r).card := by
  have h := hv r
  rw [parityOn_eq_card, ZMod.natCast_eq_zero_iff_even] at h
  have e1 : (row r).filter (fun q => v q ≠ 0) = supp v ∩ row r := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_inter, mem_supp]
    tauto
  rw [e1] at h
  have hsub : P ∩ row r ⊆ supp v ∩ row r := Finset.inter_subset_inter_right hP
  have e2 : (supp v ∩ row r) \ (P ∩ row r) = (supp v \ P) ∩ row r := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h3 := Finset.card_sdiff_add_card_eq_card hsub
  rw [e2] at h3
  obtain ⟨c, hc⟩ := h
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-- The completion `A = supp v \ P` meets the support of every odd cut in an odd number of
qubits. -/
theorem IsOddCut.odd_inter {row : ι → Finset Q} {P : Finset Q} {X : Q → ZMod 2}
    (h : IsOddCut row P X) {v : Q → ZMod 2} (hv : v ∈ kerOf row) (hP : P ⊆ supp v) :
    Odd ((supp v \ P) ∩ supp X).card := by
  have h0 : dot X v = 0 := h.check v hv
  have h1 : dot X v = ∑ q ∈ supp v, X q := by
    unfold dot
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (supp v))
      (fun q _ hq => by
        have : v q = 0 := by
          by_contra hne
          exact hq (mem_supp.2 hne)
        rw [this, mul_zero])]
    exact Finset.sum_congr rfl (fun q hq => by rw [zmod2_ne_zero.1 (mem_supp.1 hq), mul_one])
  have h2 := Finset.sum_sdiff (f := X) hP
  rw [← h1, h0, h.odd] at h2
  have h3 : parityOn (supp v \ P) X = 1 := by
    unfold parityOn
    have : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide
    exact this _ h2
  rw [parityOn_eq_card, ZMod.natCast_eq_one_iff_odd] at h3
  have e : (supp v \ P).filter (fun q => X q ≠ 0) = (supp v \ P) ∩ supp X := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_inter, mem_supp]
  rw [e] at h3
  exact h3

/-! ### C7-R12 — the list built by `clean` as a cancellation tree -/

/-- A subtree of the list built by `clean` (Q:194–211) that hangs below the charged qubit
`w` (its *entry qubit*).  Its root is a row `c` that is not odd (`idx[c] < 0`, i.e.
`b c = 0`) and contains `w`; every *other* charged qubit `w'` of `c` carries exactly one
subtree entered through `w'`.  The direct acceptance at Q:199–200 is the case where `c` has
no other charged qubit.  The index `X` is the GF(2) sum of the rows of the subtree. -/
inductive CleanTree (row : ι → Finset Q) (D : Finset Q) (b : ι → ZMod 2) :
    Q → (Q → ZMod 2) → Prop
  | node (c : ι) (w : Q) (child : Q → Q → ZMod 2) (hb : b c = 0) (hw : w ∈ row c)
      (hwD : w ∈ D)
      (hchild : ∀ w' ∈ (row c ∩ D).erase w, CleanTree row D b w' (child w')) :
      CleanTree row D b w (indicator (row c) + ∑ w' ∈ (row c ∩ D).erase w, child w')

theorem sum_mem_rowCert {row : ι → Finset Q} {b : ι → ZMod 2} (S : Finset Q)
    (child : Q → Q → ZMod 2) (h : ∀ w ∈ S, (child w, (0 : ZMod 2)) ∈ rowCert row b) :
    (∑ w ∈ S, child w, (0 : ZMod 2)) ∈ rowCert row b := by
  have e : (∑ w ∈ S, child w, (0 : ZMod 2)) = ∑ w ∈ S, (child w, (0 : ZMod 2)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]
      simp
  rw [e]
  exact Submodule.sum_mem _ h

/-- Lean target 13 (`cancellation_tree`), subtree form: the rows of a subtree entered
through `w` sum to a vector that uses no odd row and whose only charged qubit is `w`. -/
theorem CleanTree.spec {row : ι → Finset Q} {D : Finset Q} {b : ι → ZMod 2} {w : Q}
    {X : Q → ZMod 2} (h : CleanTree row D b w X) :
    (X, (0 : ZMod 2)) ∈ rowCert row b ∧ ∀ q ∈ D, X q = if q = w then 1 else 0 := by
  induction h with
  | node c w child hb hw hwD hchild ih =>
    constructor
    · have h1 : (indicator (row c), (0 : ZMod 2)) ∈ rowCert row b := by
        rw [← hb]
        exact rowCert_row row b c
      have h2 := sum_mem_rowCert ((row c ∩ D).erase w) child (fun w' hw' => (ih w' hw').1)
      have h3 := (rowCert row b).add_mem h1 h2
      rwa [Prod.mk_add_mk, add_zero] at h3
    · intro q hq
      rw [Pi.add_apply, Finset.sum_apply]
      have h3 : ∑ w' ∈ (row c ∩ D).erase w, child w' q
          = ∑ w' ∈ (row c ∩ D).erase w, (if q = w' then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl (fun w' hw' => (ih w' hw').2 q hq)
      rw [h3, Finset.sum_ite_eq]
      unfold indicator
      by_cases hqw : q = w
      · rw [hqw, ite_eq_left hw, ite_eq_right (Finset.notMem_erase w _), ite_eq_left rfl, add_zero]
      · by_cases hqc : q ∈ row c
        · rw [ite_eq_left hqc, ite_eq_left (Finset.mem_erase.2 ⟨hqw, Finset.mem_inter.2 ⟨hqc, hq⟩⟩),
            ite_eq_right hqw]
          decide
        · rw [ite_eq_right hqc,
            ite_eq_right (fun h => hqc (Finset.mem_inter.1 (Finset.mem_of_mem_erase h)).1),
            ite_eq_right hqw, add_zero]

/-- **C7-R12.**  The list returned by `clean` for an odd row `c` (root, no entry qubit:
every charged qubit of `c` carries one subtree) has GF(2) sum `X` with: `X` is a sum of
rows of which exactly the root is odd, and `X ∩ D = ∅`. -/
theorem clean_cut {row : ι → Finset Q} {D : Finset Q} {b : ι → ZMod 2} (c : ι) (hb : b c = 1)
    (child : Q → Q → ZMod 2) (hchild : ∀ w ∈ row c ∩ D, CleanTree row D b w (child w)) :
    (indicator (row c) + ∑ w ∈ row c ∩ D, child w, (1 : ZMod 2)) ∈ rowCert row b ∧
      ∀ q ∈ D, (indicator (row c) + ∑ w ∈ row c ∩ D, child w) q = 0 := by
  constructor
  · have h1 : (indicator (row c), (1 : ZMod 2)) ∈ rowCert row b := by
      rw [← hb]
      exact rowCert_row row b c
    have h2 := sum_mem_rowCert (row c ∩ D) child (fun w hw => (hchild w hw).spec.1)
    have h3 := (rowCert row b).add_mem h1 h2
    rwa [Prod.mk_add_mk, add_zero] at h3
  · intro q hq
    rw [Pi.add_apply, Finset.sum_apply]
    have h3 : ∑ w ∈ row c ∩ D, child w q
        = ∑ w ∈ row c ∩ D, (if q = w then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl (fun w hw => (hchild w hw).spec.2 q hq)
    rw [h3, Finset.sum_ite_eq]
    unfold indicator
    by_cases hqc : q ∈ row c
    · rw [ite_eq_left hqc, ite_eq_left (Finset.mem_inter.2 ⟨hqc, hq⟩)]
      decide
    · rw [ite_eq_right hqc, ite_eq_right (fun h => hqc (Finset.mem_inter.1 h).1), add_zero]

/-- **C7-R12 at a node:** the cut returned by `clean` is an odd cut disjoint from `D`. -/
theorem clean_isOddCut {row : ι → Finset Q} {D P : Finset Q} (c : ι)
    (hb : nodeRhs row P c = 1) (child : Q → Q → ZMod 2)
    (hchild : ∀ w ∈ row c ∩ D, CleanTree row D (nodeRhs row P) w (child w)) :
    IsOddCut row P (indicator (row c) + ∑ w ∈ row c ∩ D, child w) ∧
      ∀ q ∈ D, (indicator (row c) + ∑ w ∈ row c ∩ D, child w) q = 0 :=
  ⟨isOddCut_of_rowCert (clean_cut c hb child hchild).1, (clean_cut c hb child hchild).2⟩

/-! ### C7-R13 — peeling the charged columns -/

/-- A *peeling order* of the live set `L` (initially the charged set `D`): the list of
(pivot row, assigned qubit) in the order of assignment.  Each pivot row meets the current
live set in exactly its qubit (`live[c]` has a single bit, Q:223–224 and Q:256–257), which
is then removed from the live set. -/
def Peels (row : ι → Finset Q) : Finset Q → List (ι × Q) → Prop
  | _, [] => True
  | L, (c, q) :: rest => row c ∩ L = {q} ∧ Peels row (L.erase q) rest

/-- What is still live after the peeling (the "core" when the peeling ran to the end). -/
def core : Finset Q → List (ι × Q) → Finset Q
  | L, [] => L
  | L, (_, q) :: rest => core (L.erase q) rest

/-- Unit propagation (Q:222–232).  `x` holds the values assigned so far (`0` on unassigned
qubits); the single live unknown `q` of the pivot row `c` receives the current right-hand
side of `c`, i.e. `b c` plus the values already assigned in that row (`rhs[c]`). -/
def propagate (row : ι → Finset Q) (b : ι → ZMod 2) :
    List (ι × Q) → (Q → ZMod 2) → (Q → ZMod 2)
  | [], x => x
  | (c, q) :: rest, x =>
      propagate row b rest (Function.update x q (b c + parityOn (row c) x))

/-- One step of the reverse pass (Q:239): if the assigned qubit is still present in the
running sum, add its pivot row.  The second component accumulates the right-hand sides. -/
def backStep (row : ι → Finset Q) (b : ι → ZMod 2) (p : ι × Q)
    (Y : (Q → ZMod 2) × ZMod 2) : (Q → ZMod 2) × ZMod 2 :=
  if Y.1 p.2 ≠ 0 then (Y.1 + indicator (row p.1), Y.2 + b p.1) else Y

/-- The reverse pass (Q:236–239): start from the conflict row and go through the assigned
qubits in decreasing order (`foldr` treats the last element of the list first). -/
def backSub (row : ι → Finset Q) (b : ι → ZMod 2) (ps : List (ι × Q)) (cstar : ι) :
    (Q → ZMod 2) × ZMod 2 :=
  ps.foldr (backStep row b) (indicator (row cstar), b cstar)

theorem foldr_backStep_induction {row : ι → Finset Q} {b : ι → ZMod 2}
    (motive : (Q → ZMod 2) × ZMod 2 → Prop) (ps : List (ι × Q))
    (Y0 : (Q → ZMod 2) × ZMod 2) (h0 : motive Y0)
    (hstep : ∀ p ∈ ps, ∀ Y, motive Y → motive (Y.1 + indicator (row p.1), Y.2 + b p.1)) :
    motive (ps.foldr (backStep row b) Y0) := by
  induction ps with
  | nil => exact h0
  | cons p rest ih =>
    rw [List.foldr_cons]
    have hY := ih (fun p hp => hstep p (List.mem_cons_of_mem _ hp))
    unfold backStep
    split
    · exact hstep p List.mem_cons_self _ hY
    · exact hY

theorem backStep_fst_apply (row : ι → Finset Q) (b : ι → ZMod 2) (c : ι) (w : Q)
    (Y : (Q → ZMod 2) × ZMod 2) (q : Q) :
    (backStep row b (c, w) Y).1 q
      = if Y.1 w ≠ 0 then Y.1 q + indicator (row c) q else Y.1 q := by
  unfold backStep
  by_cases h : Y.1 w ≠ 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- Triangularity: the reverse pass removes every assigned qubit, so the sum vanishes on
the whole of `L` as soon as its starting value vanishes on what is still live. -/
theorem foldr_backStep_vanish {row : ι → Finset Q} {b : ι → ZMod 2} (ps : List (ι × Q)) :
    ∀ (L : Finset Q), Peels row L ps → ∀ Y0 : (Q → ZMod 2) × ZMod 2,
      (∀ q ∈ core L ps, Y0.1 q = 0) →
      ∀ q ∈ L, (ps.foldr (backStep row b) Y0).1 q = 0 := by
  induction ps with
  | nil =>
    intro L _ Y0 h0 q hq
    exact h0 q hq
  | cons p rest ih =>
    obtain ⟨c, w⟩ := p
    intro L hp Y0 h0 q hq
    obtain ⟨hrow, hrest⟩ := hp
    have ih' := ih (L.erase w) hrest Y0 h0
    have hwc : w ∈ row c := by
      have : w ∈ row c ∩ L := by rw [hrow]; exact Finset.mem_singleton_self w
      exact (Finset.mem_inter.1 this).1
    rw [List.foldr_cons, backStep_fst_apply]
    by_cases hY : (rest.foldr (backStep row b) Y0).1 w ≠ 0
    · rw [ite_eq_left hY]
      by_cases hqw : q = w
      · rw [hqw, zmod2_ne_zero.1 hY]
        unfold indicator
        rw [ite_eq_left hwc]
        decide
      · have hqc : q ∉ row c := by
          intro hc
          have : q ∈ row c ∩ L := Finset.mem_inter.2 ⟨hc, hq⟩
          rw [hrow] at this
          exact hqw (Finset.mem_singleton.1 this)
        rw [ih' q (Finset.mem_erase.2 ⟨hqw, hq⟩)]
        unfold indicator
        rw [ite_eq_right hqc, add_zero]
    · rw [ite_eq_right hY]
      by_cases hqw : q = w
      · rw [hqw]
        exact not_not.1 hY
      · exact ih' q (Finset.mem_erase.2 ⟨hqw, hq⟩)

theorem propagate_of_notMem {row : ι → Finset Q} {b : ι → ZMod 2} (ps : List (ι × Q)) :
    ∀ (L : Finset Q) (x : Q → ZMod 2), Peels row L ps →
      ∀ q, q ∉ L → propagate row b ps x q = x q := by
  induction ps with
  | nil =>
    intro L x _ q _
    rfl
  | cons p rest ih =>
    obtain ⟨c, w⟩ := p
    intro L x hp q hq
    obtain ⟨hrow, hrest⟩ := hp
    have hwL : w ∈ L := by
      have : w ∈ row c ∩ L := by rw [hrow]; exact Finset.mem_singleton_self w
      exact (Finset.mem_inter.1 this).2
    show propagate row b rest (Function.update x w (b c + parityOn (row c) x)) q = x q
    rw [ih (L.erase w) _ hrest q (fun h => hq (Finset.mem_of_mem_erase h))]
    have hne : q ≠ w := fun h => hq (h ▸ hwL)
    rw [Function.update_of_ne hne]

/-- The propagated values satisfy the equation of every pivot row. -/
theorem propagate_pivot {row : ι → Finset Q} {b : ι → ZMod 2} (ps : List (ι × Q)) :
    ∀ (L : Finset Q) (x : Q → ZMod 2), Peels row L ps → (∀ q ∈ L, x q = 0) →
      ∀ p ∈ ps, parityOn (row p.1) (propagate row b ps x) = b p.1 := by
  induction ps with
  | nil =>
    intro L x _ _ p hp
    simp at hp
  | cons p0 rest ih =>
    obtain ⟨c, w⟩ := p0
    intro L x hp hx p hmem
    obtain ⟨hrow, hrest⟩ := hp
    have hw : w ∈ row c ∩ L := by rw [hrow]; exact Finset.mem_singleton_self w
    have hwc : w ∈ row c := (Finset.mem_inter.1 hw).1
    have hwL : w ∈ L := (Finset.mem_inter.1 hw).2
    have hx'0 : ∀ q ∈ L.erase w,
        Function.update x w (b c + parityOn (row c) x) q = 0 := by
      intro q hq
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
      exact hx q (Finset.mem_of_mem_erase hq)
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · show parityOn (row c)
        (propagate row b rest (Function.update x w (b c + parityOn (row c) x))) = b c
      have h1 : parityOn (row c)
          (propagate row b rest (Function.update x w (b c + parityOn (row c) x)))
          = parityOn (row c) (Function.update x w (b c + parityOn (row c) x)) := by
        unfold parityOn
        refine Finset.sum_congr rfl (fun q hq => propagate_of_notMem rest (L.erase w) _ hrest q ?_)
        intro hqe
        have : q ∈ row c ∩ L := Finset.mem_inter.2 ⟨hq, Finset.mem_of_mem_erase hqe⟩
        rw [hrow] at this
        exact Finset.ne_of_mem_erase hqe (Finset.mem_singleton.1 this)
      rw [h1]
      have h2 : ∑ q ∈ row c \ {w}, x q = ∑ q ∈ row c, x q := by
        rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ hwc, hx w hwL, zero_add]
      show ∑ q ∈ row c, Function.update x w (b c + parityOn (row c) x) q = b c
      rw [Finset.sum_update_of_mem hwc, h2]
      unfold parityOn
      rw [add_assoc, zmod2_add_self, add_zero]
    · exact ih (L.erase w) _ hrest hx'0 p hmem'

/-- **C7-R13, peeling returns an additional odd cut.**  Let `ps` be a peeling order of the
charged set `D` (unit propagation, started with no assignment), stopped at a *conflict
row* `cstar`: no live unknown is left in it (`hlive`, `live[v] == 0`) and its current
right-hand side is `1` (`hconf`, `rhs[v] == 1`, Q:221 and Q:229).  Then the reverse pass
returns `(X, β) = backSub …` with
* `β = 1`: the rows added contain an odd number of odd rows;
* `(X, β)` is a row certificate: `X` is the GF(2) sum of the rows added;
* `X ∩ D = ∅`, so `X` is disjoint from every earlier cut (they lie in `D`). -/
theorem erasureCut_sound {row : ι → Finset Q} {D : Finset Q} {b : ι → ZMod 2}
    {ps : List (ι × Q)} (hps : Peels row D ps) {cstar : ι}
    (hlive : ∀ q ∈ row cstar, q ∉ core D ps)
    (hconf : b cstar + parityOn (row cstar) (propagate row b ps 0) = 1) :
    (backSub row b ps cstar).2 = 1 ∧ backSub row b ps cstar ∈ rowCert row b ∧
      ∀ q ∈ D, (backSub row b ps cstar).1 q = 0 := by
  have hvan : ∀ q ∈ D, (backSub row b ps cstar).1 q = 0 :=
    foldr_backStep_vanish ps D hps _ (fun q hq => by
      show indicator (row cstar) q = 0
      unfold indicator
      rw [ite_eq_right (fun h => hlive q h hq)])
  have hmem : backSub row b ps cstar ∈ rowCert row b :=
    foldr_backStep_induction (fun Y => Y ∈ rowCert row b) ps _ (rowCert_row row b cstar)
      (fun p _ Y hY => (rowCert row b).add_mem hY (rowCert_row row b p.1))
  have hpiv : ∀ p ∈ ps, parityOn (row p.1) (propagate row b ps 0) = b p.1 :=
    propagate_pivot ps D 0 hps (fun _ _ => rfl)
  have hx0 : ∀ q, q ∉ D → propagate row b ps 0 q = 0 :=
    fun q hq => propagate_of_notMem ps D 0 hps q hq
  have hpar : dot (backSub row b ps cstar).1 (propagate row b ps 0)
      = (backSub row b ps cstar).2 + 1 :=
    foldr_backStep_induction
      (fun Y => dot Y.1 (propagate row b ps 0) = Y.2 + 1) ps _
      (by
        show dot (indicator (row cstar)) (propagate row b ps 0) = b cstar + 1
        rw [dot_indicator]
        have : ∀ a s : ZMod 2, a + s = 1 → s = a + 1 := by decide
        exact this _ _ hconf)
      (fun p hp Y hY => by
        show dot (Y.1 + indicator (row p.1)) (propagate row b ps 0) = Y.2 + b p.1 + 1
        rw [dot_add_left, dot_indicator, hY, hpiv p hp]
        ring)
  have hzero : dot (backSub row b ps cstar).1 (propagate row b ps 0) = 0 := by
    unfold dot
    refine Finset.sum_eq_zero (fun q _ => ?_)
    by_cases hq : q ∈ D
    · rw [hvan q hq, zero_mul]
    · rw [hx0 q hq, mul_zero]
  refine ⟨?_, hmem, hvan⟩
  rw [hzero] at hpar
  have : ∀ a : ZMod 2, 0 = a + 1 → a = 1 := by decide
  exact this _ hpar

/-- **C7-R13 at a node:** with the right-hand side of the node (`1` on the odd rows), the
vector returned by the reverse pass is an odd cut disjoint from `D`. -/
theorem erasureCut_isOddCut {row : ι → Finset Q} {D P : Finset Q} {ps : List (ι × Q)}
    (hps : Peels row D ps) {cstar : ι} (hlive : ∀ q ∈ row cstar, q ∉ core D ps)
    (hconf : nodeRhs row P cstar
      + parityOn (row cstar) (propagate row (nodeRhs row P) ps 0) = 1) :
    IsOddCut row P (backSub row (nodeRhs row P) ps cstar).1 ∧
      ∀ q ∈ D, (backSub row (nodeRhs row P) ps cstar).1 q = 0 := by
  obtain ⟨h1, h2, h3⟩ := erasureCut_sound hps hlive hconf
  refine ⟨isOddCut_of_rowCert ?_, h3⟩
  rw [← h1]
  exact h2

end Node

/-! ## §5  C7-R14 — linear labels and the test `fewExtra`

Labels take values in any commutative monoid `M` in which `x + x = 0` (the program:
64-bit words under XOR). -/

section Labels

variable {ι Q : Type*} [Fintype Q] [DecidableEq Q] {M : Type*} [AddCommMonoid M]

theorem nsmul_eq_ite_odd (h2 : ∀ x : M, x + x = 0) (n : ℕ) (x : M) :
    n • x = if Odd n then x else 0 := by
  induction n with
  | zero => rw [zero_nsmul, ite_eq_right Nat.not_odd_zero]
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases hn : Odd n
    · rw [ite_eq_left hn, ite_eq_right (fun h => (Nat.odd_add_one.1 h) hn), h2]
    · rw [ite_eq_right hn, ite_eq_left (Nat.odd_add_one.2 hn), zero_add]

/-- Signature of a column: the sum of the labels of the rows through `q`
(`label[a[0]]^label[a[1]]^label[a[2]]^label[a[3]]`, Q:272). -/
def sig [Fintype ι] (row : ι → Finset Q) (lam : ι → M) (q : Q) : M :=
  ∑ r ∈ univ.filter (fun r => q ∈ row r), lam r

/-- The signatures of a set of columns add up to the labels of the rows it meets oddly. -/
theorem sum_sig [Fintype ι] (row : ι → Finset Q) (h2 : ∀ x : M, x + x = 0) (lam : ι → M)
    (A : Finset Q) :
    ∑ q ∈ A, sig row lam q = ∑ r ∈ univ.filter (fun r => Odd (A ∩ row r).card), lam r := by
  unfold sig
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, nsmul_eq_ite_odd h2]

/-- **C7-R14 (ii).**  If the labels annihilate every charged column (`sig = 0` on `D`),
then for every completion `A` (odd exactly on the rows of `O`) the residual
`T = Σ_{r ∈ O} λ_r` equals the sum of the signatures of the columns of `A` outside `D`. -/
theorem label_identity [Fintype ι] (row : ι → Finset Q) (h2 : ∀ x : M, x + x = 0)
    (lam : ι → M) {D : Finset Q} (hD : ∀ q ∈ D, sig row lam q = 0) {O : Finset ι}
    {A : Finset Q} (hA : ∀ r, Odd (A ∩ row r).card ↔ r ∈ O) :
    ∑ r ∈ O, lam r = ∑ q ∈ A \ D, sig row lam q := by
  have h1 : ∑ q ∈ A \ D, sig row lam q = ∑ q ∈ A, sig row lam q :=
    Finset.sum_subset Finset.sdiff_subset (fun q hqA hq => hD q (by
      by_contra hqD
      exact hq (Finset.mem_sdiff.2 ⟨hqA, hqD⟩)))
  have h3 : univ.filter (fun r => Odd (A ∩ row r).card) = O := by
    ext r
    simp [hA r]
  rw [h1, sum_sig row h2, h3]

/-- One step of the label back-substitution (Q:264–266):
`label[c] ^= label[a[0]]^label[a[1]]^label[a[2]]^label[a[3]]` for the pivot `(c, q)`,
`a` the rows through `q`. -/
def labelStep [Fintype ι] [DecidableEq ι] (row : ι → Finset Q) (p : ι × Q) (lam : ι → M) :
    ι → M :=
  Function.update lam p.1 (lam p.1 + sig row lam p.2)

/-- The labels built by `fewExtra` from the initial labels `lam0` along a peeling order,
last pivot first (Q:263–266). -/
def labels [Fintype ι] [DecidableEq ι] (row : ι → Finset Q) (ps : List (ι × Q))
    (lam0 : ι → M) : ι → M :=
  ps.foldr (labelStep row) lam0

/-- **C7-R14 (iii), peeling produces labels annihilating the charged columns.**  Let `ps`
be a peeling order of `L` (in the program: of the charged set `D`, run until no row has a
single live unknown) and let the initial labels have signature `0` on every column that is
still live (in the program: label `0` on every row with a live incidence, Q:263, see
`sig_eq_zero_of_core`).  Then after the back-substitution every column of `L` has signature
`0`.  No hypothesis on the degree of the columns is needed. -/
theorem labels_annihilate [Fintype ι] [DecidableEq ι] {row : ι → Finset Q}
    (h2 : ∀ x : M, x + x = 0) (ps : List (ι × Q)) :
    ∀ (L : Finset Q), Peels row L ps → ∀ lam0 : ι → M,
      (∀ q ∈ core L ps, sig row lam0 q = 0) →
      ∀ q ∈ L, sig row (labels row ps lam0) q = 0 := by
  induction ps with
  | nil =>
    intro L _ lam0 h0 q hq
    exact h0 q hq
  | cons p rest ih =>
    obtain ⟨c, w⟩ := p
    intro L hp lam0 h0 q hq
    obtain ⟨hrow, hrest⟩ := hp
    have ih' := ih (L.erase w) hrest lam0 h0
    have hwc : w ∈ row c := by
      have : w ∈ row c ∩ L := by rw [hrow]; exact Finset.mem_singleton_self w
      exact (Finset.mem_inter.1 this).1
    show sig row (Function.update (labels row rest lam0) c
      (labels row rest lam0 c + sig row (labels row rest lam0) w)) q = 0
    by_cases hqw : q = w
    · rw [hqw]
      unfold sig
      have hc : c ∈ univ.filter (fun r => w ∈ row r) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hwc⟩
      rw [Finset.sum_update_of_mem hc, Finset.sdiff_singleton_eq_erase,
        ← Finset.add_sum_erase _ _ hc]
      have e : ∀ a b : M, a + (a + b) + b = (a + a) + (b + b) := fun a b => by abel
      rw [e, h2, h2, add_zero]
    · have hqc : q ∉ row c := by
        intro hc
        have : q ∈ row c ∩ L := Finset.mem_inter.2 ⟨hc, hq⟩
        rw [hrow] at this
        exact hqw (Finset.mem_singleton.1 this)
      have e : sig row (Function.update (labels row rest lam0) c
          (labels row rest lam0 c + sig row (labels row rest lam0) w)) q
          = sig row (labels row rest lam0) q := by
        unfold sig
        refine Finset.sum_congr rfl (fun r hr => Function.update_of_ne ?_ _ _)
        rintro rfl
        exact hqc (Finset.mem_filter.1 hr).2
      rw [e]
      exact ih' q (Finset.mem_erase.2 ⟨hqw, hq⟩)

/-- The program's initial labels: `0` on every row that still has a live incidence
(Q:263).  Then every live column has signature `0`. -/
theorem sig_eq_zero_of_core [Fintype ι] {row : ι → Finset Q} {lam0 : ι → M} {S : Finset Q}
    (h : ∀ r, (row r ∩ S).Nonempty → lam0 r = 0) {q : Q} (hq : q ∈ S) :
    sig row lam0 q = 0 := by
  unfold sig
  exact Finset.sum_eq_zero (fun r hr =>
    h r ⟨q, Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hr).2, hq⟩⟩)

/-- **The peeling dichotomy** (C7-R13 with C7-R14 (iii)).  For a peeling order `ps` of the
charged set `D`:
* the labels built along `ps` from initial labels vanishing on the rows that are still
  live annihilate every charged column — always; and
* whenever a row `cstar` without live unknown has right-hand side `1` after propagation,
  the reverse pass returns an additional odd cut disjoint from `D`. -/
theorem peeling_dichotomy [Fintype ι] [DecidableEq ι] {row : ι → Finset Q} {D P : Finset Q}
    (h2 : ∀ x : M, x + x = 0) {ps : List (ι × Q)} (hps : Peels row D ps) (lam0 : ι → M)
    (hlam0 : ∀ r, (row r ∩ core D ps).Nonempty → lam0 r = 0) :
    (∀ q ∈ D, sig row (labels row ps lam0) q = 0) ∧
    ∀ cstar : ι, (∀ q ∈ row cstar, q ∉ core D ps) →
      nodeRhs row P cstar + parityOn (row cstar) (propagate row (nodeRhs row P) ps 0) = 1 →
      IsOddCut row P (backSub row (nodeRhs row P) ps cstar).1 ∧
        ∀ q ∈ D, (backSub row (nodeRhs row P) ps cstar).1 q = 0 :=
  ⟨labels_annihilate h2 ps D hps lam0 (fun _ hq => sig_eq_zero_of_core hlam0 hq),
    fun _ hlive hconf => erasureCut_isOddCut hps hlive hconf⟩

/-- **The return value of `fewExtra(e)`** (Q:251–284), `true` = "a completion is possible".
`σ` are the column signatures, `T` the residual (`target`), `U` the unbanned qubits.
The function returns `true` if `T = 0`; `false` if `e = 0`; `true` if some unbanned column
has signature `T`; and — **only when `e = 2`** (Q:274) — `true` if two unbanned columns with
nonzero signatures add up to `T`; otherwise `false`. -/
def FewExtraPossible (σ : Q → M) (T : M) (U : Finset Q) (e : ℕ) : Prop :=
  T = 0 ∨ (e ≠ 0 ∧ ((∃ q ∈ U, σ q = T) ∨
    (e = 2 ∧ ∃ q ∈ U, ∃ q' ∈ U, σ q ≠ 0 ∧ σ q' ≠ 0 ∧ σ q + σ q' = T)))

/-- **C7-R14, budget 0:** no column outside `D`, so the residual is `0`. -/
theorem fewExtra_budget_zero {σ : Q → M} {A : Finset Q} (hA : A.card ≤ 0) :
    ∑ q ∈ A, σ q = 0 := by
  have h : A = ∅ := Finset.card_eq_zero.1 (by omega)
  rw [h, Finset.sum_empty]

/-- **C7-R14, budget 1:** the residual is `0` or the signature of one unbanned column. -/
theorem fewExtra_budget_one {σ : Q → M} {U A : Finset Q} (hAU : A ⊆ U) (hA : A.card ≤ 1) :
    ∑ q ∈ A, σ q = 0 ∨ ∃ q ∈ U, σ q = ∑ q ∈ A, σ q := by
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · left
    exact fewExtra_budget_zero (by omega)
  · right
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (by omega : A.card = 1)
    exact ⟨a, hAU (Finset.mem_singleton_self a), by rw [Finset.sum_singleton]⟩

/-- **C7-R14, budget 2:** the residual is `0`, or the signature of one unbanned column, or
the sum of the signatures of two different unbanned columns. -/
theorem fewExtra_budget_two {σ : Q → M} {U A : Finset Q} (hAU : A ⊆ U) (hA : A.card ≤ 2) :
    ∑ q ∈ A, σ q = 0 ∨ (∃ q ∈ U, σ q = ∑ q ∈ A, σ q) ∨
      ∃ q ∈ U, ∃ q' ∈ U, q ≠ q' ∧ σ q + σ q' = ∑ q ∈ A, σ q := by
  rcases Nat.lt_or_ge A.card 2 with h | h
  · rcases fewExtra_budget_one (σ := σ) hAU (by omega) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · obtain ⟨a, a', hne, rfl⟩ := Finset.card_eq_two.1 (by omega : A.card = 2)
    refine Or.inr (Or.inr ⟨a, hAU (by simp), a', hAU (by simp), hne, ?_⟩)
    rw [Finset.sum_pair hne]

/-- **C7-R14, the test is sound for budgets `e ≤ 2`.**  If the columns of a completion
outside `D` (a set `A ⊆ U` of at most `e ≤ 2` columns) have signatures adding up to `T`,
the program's test returns "possible".  Contrapositive: a `false` from `fewExtra(e)` with
`e ≤ 2` rules out every completion. -/
theorem fewExtra_sound {σ : Q → M} {T : M} {U A : Finset Q} {e : ℕ} (he : e ≤ 2)
    (hAU : A ⊆ U) (hcard : A.card ≤ e) (hsum : ∑ q ∈ A, σ q = T) :
    FewExtraPossible σ T U e := by
  subst hsum
  unfold FewExtraPossible
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · left
    exact fewExtra_budget_zero (by omega)
  · rcases Nat.lt_or_ge A.card 2 with h | h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (by omega : A.card = 1)
      right
      refine ⟨by omega, Or.inl ⟨a, hAU (Finset.mem_singleton_self a), ?_⟩⟩
      rw [Finset.sum_singleton]
    · obtain ⟨a, a', hne, rfl⟩ := Finset.card_eq_two.1 (by omega : A.card = 2)
      have he2 : e = 2 := by omega
      rw [Finset.sum_pair hne]
      by_cases ha : σ a = 0
      · right
        exact ⟨by omega, Or.inl ⟨a', hAU (by simp), by rw [ha, zero_add]⟩⟩
      · by_cases ha' : σ a' = 0
        · right
          exact ⟨by omega, Or.inl ⟨a, hAU (by simp), by rw [ha', add_zero]⟩⟩
        · right
          exact ⟨by omega, Or.inr ⟨he2, a, hAU (by simp), a', hAU (by simp), ha, ha', rfl⟩⟩

/-- **C7-R14 fails at budget 3** (the reviewer's warning about a build with `HGAP = 3`).
Three columns with signatures `(1,0,0)`, `(0,1,0)`, `(0,0,1)` add up to `T = (1,1,1) ≠ 0`,
but no single column has signature `T`, and with `e = 3` the pair test is skipped: the
function returns "impossible" although three outside columns realise the residual. -/
theorem fewExtra_unsound_three :
    ∃ (σ : Fin 3 → ZMod 2 × ZMod 2 × ZMod 2) (T : ZMod 2 × ZMod 2 × ZMod 2)
      (A : Finset (Fin 3)),
      A.card ≤ 3 ∧ ∑ q ∈ A, σ q = T ∧ ¬ FewExtraPossible σ T univ 3 := by
  refine ⟨![(1, 0, 0), (0, 1, 0), (0, 0, 1)], (1, 1, 1), univ, by decide, by decide, ?_⟩
  unfold FewExtraPossible
  decide

/-- **C7-R14 assembled (label test for a completion).**  Labels annihilating `D`; a
completion `A ⊆ U` that is odd exactly on the rows of `O` and has at most `e ≤ 2` columns
outside `D`.  Then `fewExtra(e)`, run on the signatures and the residual
`T = Σ_{r ∈ O} λ_r`, returns "possible". -/
theorem labelTest_sound [Fintype ι] (row : ι → Finset Q) (h2 : ∀ x : M, x + x = 0)
    (lam : ι → M) {D U : Finset Q} (hD : ∀ q ∈ D, sig row lam q = 0) {O : Finset ι}
    {A : Finset Q} (hA : ∀ r, Odd (A ∩ row r).card ↔ r ∈ O) (hAU : A ⊆ U) {e : ℕ}
    (he : e ≤ 2) (hout : (A \ D).card ≤ e) :
    FewExtraPossible (sig row lam) (∑ r ∈ O, lam r) U e :=
  fewExtra_sound he (fun _ hq => hAU (Finset.mem_sdiff.1 hq).1) hout
    (label_identity row h2 lam hD hA).symm

/-- **C7-R11–R14 for a target, in the form of the shared library.**  `v ∈ ker H` is the
target (weight `≤ W`), `P ⊆ supp v` the selected qubits, `U` the unbanned qubits (every
further qubit of `v` is unbanned).  `X i` are `k` odd cuts whose supports are pairwise
disjoint on `U` and lie in the charged set `D` there (the cuts counted by `pack`), and the
labels annihilate `D`.  If `W ≤ |P| + k + e` (i.e. `left − k ≤ e`) with `e ≤ 2`, then
`fewExtra(e)` returns "possible" for the residual of the odd rows.  Hence a `false` from
`fewExtra` prunes no node that lies on the path to a target. -/
theorem labelTest_target [Fintype ι] {row : ι → Finset Q} (h2 : ∀ x : M, x + x = 0)
    {v : Q → ZMod 2} (hv : v ∈ kerOf row) {P U D : Finset Q} (hP : P ⊆ supp v)
    (hU : ∀ q, v q ≠ 0 → q ∉ P → q ∈ U) {κ : Type*} [Fintype κ] (X : κ → Q → ZMod 2)
    (hX : ∀ i, IsOddCut row P (X i))
    (hdisj : ∀ i j, i ≠ j → ∀ q ∈ U, X i q ≠ 0 → X j q = 0)
    (hXD : ∀ i, ∀ q ∈ U, X i q ≠ 0 → q ∈ D) (lam : ι → M)
    (hD : ∀ q ∈ D, sig row lam q = 0) {W e : ℕ} (hW : wt v ≤ W)
    (hbudget : W ≤ P.card + Fintype.card κ + e) (he : e ≤ 2) :
    FewExtraPossible (sig row lam)
      (∑ r ∈ univ.filter (fun r => Odd (P ∩ row r).card), lam r) U e := by
  have hAU : supp v \ P ⊆ U := by
    intro q hq
    exact hU q (mem_supp.1 (Finset.mem_sdiff.1 hq).1) (Finset.mem_sdiff.1 hq).2
  have hA : ∀ r, Odd ((supp v \ P) ∩ row r).card ↔
      r ∈ univ.filter (fun r => Odd (P ∩ row r).card) := by
    intro r
    rw [completion_parity hv hP r]
    simp
  have hcuts := card_add_card_sdiff_le (univ : Finset κ) (fun i => U ∩ supp (X i))
    (by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro q hqi hqj
      exact mem_supp.1 (Finset.mem_inter.1 hqj).2
        (hdisj i j hij q (Finset.mem_inter.1 hqi).1 (mem_supp.1 (Finset.mem_inter.1 hqi).2)))
    (D := D)
    (by
      intro i _ q hq
      exact hXD i q (Finset.mem_inter.1 hq).1 (mem_supp.1 (Finset.mem_inter.1 hq).2))
    (A := supp v \ P)
    (by
      intro i _
      have hodd := (hX i).odd_inter hv hP
      obtain ⟨q, hq⟩ := Finset.card_pos.1 hodd.pos
      exact ⟨q, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hq).1,
        Finset.mem_inter.2 ⟨hAU (Finset.mem_inter.1 hq).1, (Finset.mem_inter.1 hq).2⟩⟩⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card hP
  rw [Finset.card_univ] at hcuts
  have hout : ((supp v \ P) \ D).card ≤ e := by
    unfold wt at hW
    omega
  exact labelTest_sound row h2 lam hD hA hAU he hout

end Labels

/-! ## §6  C7-R7 — the row-space test -/

section Echelon

variable {α : Type*} [LinearOrder α]

/-- The table `echelon[]` (Q:31–39): `P` is the set of positions holding a vector, and the
vector stored at `j` has its lowest set bit at `j`. -/
def IsEchelon (P : Finset α) (e : α → α → ZMod 2) : Prop :=
  ∀ j ∈ P, e j j = 1 ∧ ∀ i, i < j → e j i = 0

/-- The lowest set bit of a nonzero combination of stored vectors is a pivot. -/
theorem lowest_bit_of_mem_span {P : Finset α} {e : α → α → ZMod 2} (he : IsEchelon P e)
    {y : α → ZMod 2} (hy : y ∈ Submodule.span (ZMod 2) (e '' (↑P : Set α))) :
    y = 0 ∨ ∃ j ∈ P, y j = 1 ∧ ∀ i, i < j → y i = 0 := by
  rw [Finsupp.mem_span_image_iff_linearCombination] at hy
  obtain ⟨l, hl, rfl⟩ := hy
  rw [Finsupp.mem_supported] at hl
  have hP : ∀ j ∈ l.support, j ∈ P := fun j hj => Finset.mem_coe.1 (hl (Finset.mem_coe.2 hj))
  have hsum : (l.sum fun i a => a • e i) = ∑ j ∈ l.support, l j • e j := rfl
  rw [Finsupp.linearCombination_apply, hsum]
  by_cases hne : l.support.Nonempty
  · right
    have hmin := Finset.min'_mem _ hne
    refine ⟨l.support.min' hne, hP _ hmin, ?_, ?_⟩
    · rw [Finset.sum_apply, Finset.sum_eq_single (l.support.min' hne)]
      · have h1 : l (l.support.min' hne) = 1 := zmod2_ne_zero.1 (Finsupp.mem_support_iff.1 hmin)
        rw [Pi.smul_apply, h1, (he _ (hP _ hmin)).1, smul_eq_mul, mul_one]
      · intro j hj hne'
        have hlt : l.support.min' hne < j :=
          lt_of_le_of_ne (Finset.min'_le _ j hj) (Ne.symm hne')
        rw [Pi.smul_apply, (he j (hP j hj)).2 _ hlt, smul_zero]
      · intro h
        exact absurd hmin h
    · intro i hi
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hlt : i < j := lt_of_lt_of_le hi (Finset.min'_le _ j hj)
      rw [Pi.smul_apply, (he j (hP j hj)).2 _ hlt, smul_zero]
  · left
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]

/-- "Not in span G at the first set bit with empty `echelon[j]`" (Q:67). -/
theorem notMem_span_of_lowest_not_pivot {P : Finset α} {e : α → α → ZMod 2}
    (he : IsEchelon P e) {x : α → ZMod 2} {j : α} (hj : j ∉ P) (hxj : x j ≠ 0)
    (hlow : ∀ i, i < j → x i = 0) : x ∉ Submodule.span (ZMod 2) (e '' (↑P : Set α)) := by
  intro hx
  rcases lowest_bit_of_mem_span he hx with h0 | ⟨j', hj', h1, h2⟩
  · rw [h0] at hxj
    exact hxj rfl
  · rcases lt_trichotomy j j' with h | h | h
    · exact hxj (h2 j h)
    · exact hj (h ▸ hj')
    · have h3 := hlow j' h
      rw [h1] at h3
      exact one_ne_zero h3

/-- The scan of `nontrivial` (Q:63–71) over the positions `js`: at a set bit `j`, return
`true` ("not in span G") if nothing is stored at `j`, otherwise add the stored vector. -/
def scan (P : Finset α) (e : α → α → ZMod 2) : List α → (α → ZMod 2) → Bool
  | [], _ => false
  | j :: js, x =>
      if x j ≠ 0 then (if j ∈ P then scan P e js (x + e j) else true) else scan P e js x

theorem scan_cons (P : Finset α) (e : α → α → ZMod 2) (j : α) (js : List α) (x : α → ZMod 2) :
    scan P e (j :: js) x
      = if x j ≠ 0 then (if j ∈ P then scan P e js (x + e j) else true) else scan P e js x :=
  rfl

/-- Correctness of the scan on a final segment `js` of the positions, listed increasingly,
for a vector that vanishes before the segment. -/
theorem scan_eq_true_iff {P : Finset α} {e : α → α → ZMod 2} (he : IsEchelon P e)
    (js : List α) :
    js.Pairwise (· < ·) → (∀ i, i ∉ js → ∀ j ∈ js, i < j) →
      ∀ x : α → ZMod 2, (∀ i, i ∉ js → x i = 0) →
        (scan P e js x = true ↔ x ∉ Submodule.span (ZMod 2) (e '' (↑P : Set α))) := by
  induction js with
  | nil =>
    intro _ _ x hx
    have h0 : x = 0 := funext (fun i => hx i (List.not_mem_nil))
    rw [h0]
    constructor
    · intro h
      exact absurd (show false = true from h) Bool.false_ne_true
    · intro h
      exact absurd (Submodule.zero_mem _) h
  | cons j js ih =>
    intro hsorted hupper x hx
    rw [List.pairwise_cons] at hsorted
    obtain ⟨hjlt, hsorted'⟩ := hsorted
    have hnot : ∀ i, i ≠ j → i ∉ js → i ∉ j :: js := by
      intro i hij hi hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact hij h
      · exact hi h
    have hupper' : ∀ i, i ∉ js → ∀ j' ∈ js, i < j' := by
      intro i hi j' hj'
      by_cases hij : i = j
      · rw [hij]
        exact hjlt j' hj'
      · exact hupper i (hnot i hij hi) j' (List.mem_cons_of_mem _ hj')
    have hbelow : ∀ i, i < j → x i = 0 := by
      intro i hi
      apply hx
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact absurd h (ne_of_lt hi)
      · exact absurd (hjlt i h) (not_lt_of_gt hi)
    rw [scan_cons]
    by_cases hxj : x j ≠ 0
    · by_cases hjP : j ∈ P
      · rw [ite_eq_left hxj, ite_eq_left hjP]
        have hx' : ∀ i, i ∉ js → (x + e j) i = 0 := by
          intro i hi
          by_cases hij : i = j
          · rw [hij, Pi.add_apply, zmod2_ne_zero.1 hxj, (he j hjP).1]
            decide
          · have hlt : i < j := hupper i (hnot i hij hi) j List.mem_cons_self
            rw [Pi.add_apply, hbelow i hlt, (he j hjP).2 i hlt, add_zero]
        rw [ih hsorted' hupper' (x + e j) hx']
        have hmem : e j ∈ Submodule.span (ZMod 2) (e '' (↑P : Set α)) :=
          Submodule.subset_span ⟨j, Finset.mem_coe.2 hjP, rfl⟩
        have e2 : x + e j + e j = x := by
          funext i
          rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
        constructor
        · intro h hxs
          exact h (Submodule.add_mem _ hxs hmem)
        · intro h hxs
          apply h
          have h3 := Submodule.add_mem _ hxs hmem
          rwa [e2] at h3
      · rw [ite_eq_left hxj, ite_eq_right hjP]
        exact ⟨fun _ => notMem_span_of_lowest_not_pivot he hjP hxj hbelow, fun _ => rfl⟩
    · rw [ite_eq_right hxj]
      have hx' : ∀ i, i ∉ js → x i = 0 := by
        intro i hi
        by_cases hij : i = j
        · rw [hij]
          exact not_not.1 hxj
        · exact hx i (hnot i hij hi)
      exact ih hsorted' hupper' x hx'

/-- **C7-R7, membership test.**  With the stored vectors in echelon form, the scan over all
positions `0, …, n−1` returns `true` exactly when `x` is not in their span.  (That the
insertion loop Q:32–39 produces an echelon family with the same span as the rows of `G` is
not modelled here.) -/
theorem nontrivial_correct {n : ℕ} {P : Finset (Fin n)} {e : Fin n → Fin n → ZMod 2}
    (he : IsEchelon P e) (x : Fin n → ZMod 2) :
    scan P e (List.finRange n) x = true ↔
      x ∉ Submodule.span (ZMod 2) (e '' (↑P : Set (Fin n))) :=
  scan_eq_true_iff he _ (List.pairwise_lt_finRange n)
    (fun i hi => absurd (List.mem_finRange i) hi) x
    (fun i hi => absurd (List.mem_finRange i) hi)

/-- One insertion into the table (Q:35–38): scan the positions; at a set bit holding a
stored vector add that vector, at the first set bit holding none store the current vector
there.  A vector that reduces to zero is dropped. -/
def insertRow (P : Finset α) (e : α → α → ZMod 2) :
    List α → (α → ZMod 2) → Finset α × (α → α → ZMod 2)
  | [], _ => (P, e)
  | j :: js, a =>
      if a j ≠ 0 then
        (if j ∈ P then insertRow P e js (a + e j) else (insert j P, Function.update e j a))
      else insertRow P e js a

theorem insertRow_cons (P : Finset α) (e : α → α → ZMod 2) (j : α) (js : List α)
    (a : α → ZMod 2) :
    insertRow P e (j :: js) a
      = if a j ≠ 0 then
          (if j ∈ P then insertRow P e js (a + e j) else (insert j P, Function.update e j a))
        else insertRow P e js a :=
  rfl

/-- An insertion keeps the table in echelon form and enlarges its span by the inserted
vector. -/
theorem insertRow_spec {P : Finset α} {e : α → α → ZMod 2} (he : IsEchelon P e)
    (js : List α) :
    js.Pairwise (· < ·) → (∀ i, i ∉ js → ∀ j ∈ js, i < j) →
      ∀ a : α → ZMod 2, (∀ i, i ∉ js → a i = 0) →
        IsEchelon (insertRow P e js a).1 (insertRow P e js a).2 ∧
        Submodule.span (ZMod 2) ((insertRow P e js a).2 '' (↑(insertRow P e js a).1 : Set α))
          = Submodule.span (ZMod 2) (e '' (↑P : Set α)) ⊔ Submodule.span (ZMod 2) {a} := by
  induction js with
  | nil =>
    intro _ _ a ha
    have h0 : a = 0 := funext (fun i => ha i List.not_mem_nil)
    refine ⟨he, ?_⟩
    show Submodule.span (ZMod 2) (e '' (↑P : Set α)) = _
    rw [h0]
    simp
  | cons j js ih =>
    intro hsorted hupper a ha
    rw [List.pairwise_cons] at hsorted
    obtain ⟨hjlt, hsorted'⟩ := hsorted
    have hnot : ∀ i, i ≠ j → i ∉ js → i ∉ j :: js := by
      intro i hij hi hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact hij h
      · exact hi h
    have hupper' : ∀ i, i ∉ js → ∀ j' ∈ js, i < j' := by
      intro i hi j' hj'
      by_cases hij : i = j
      · rw [hij]
        exact hjlt j' hj'
      · exact hupper i (hnot i hij hi) j' (List.mem_cons_of_mem _ hj')
    have hbelow : ∀ i, i < j → a i = 0 := by
      intro i hi
      apply ha
      intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact absurd h (ne_of_lt hi)
      · exact absurd (hjlt i h) (not_lt_of_gt hi)
    rw [insertRow_cons]
    by_cases haj : a j ≠ 0
    · by_cases hjP : j ∈ P
      · rw [ite_eq_left haj, ite_eq_left hjP]
        have ha' : ∀ i, i ∉ js → (a + e j) i = 0 := by
          intro i hi
          by_cases hij : i = j
          · rw [hij, Pi.add_apply, zmod2_ne_zero.1 haj, (he j hjP).1]
            decide
          · have hlt : i < j := hupper i (hnot i hij hi) j List.mem_cons_self
            rw [Pi.add_apply, hbelow i hlt, (he j hjP).2 i hlt, add_zero]
        obtain ⟨h1, h2⟩ := ih hsorted' hupper' (a + e j) ha'
        refine ⟨h1, ?_⟩
        rw [h2]
        have hmem : e j ∈ Submodule.span (ZMod 2) (e '' (↑P : Set α)) :=
          Submodule.subset_span ⟨j, Finset.mem_coe.2 hjP, rfl⟩
        have e2 : a + e j + e j = a := by
          funext i
          rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
        apply le_antisymm
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.add_mem _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
            (Submodule.mem_sup_left hmem)
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          have h3 := Submodule.add_mem _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (a + e j)))
            (Submodule.mem_sup_left (T := Submodule.span (ZMod 2) {a + e j}) hmem)
          rwa [e2] at h3
      · rw [ite_eq_left haj, ite_eq_right hjP]
        constructor
        · intro j' hj'
          rcases Finset.mem_insert.1 hj' with rfl | hj'P
          · show Function.update e j' a j' j' = 1 ∧ ∀ i, i < j' → Function.update e j' a j' i = 0
            rw [Function.update_self]
            exact ⟨zmod2_ne_zero.1 haj, hbelow⟩
          · have hne : j' ≠ j := fun h => hjP (h ▸ hj'P)
            show Function.update e j a j' j' = 1 ∧ ∀ i, i < j' → Function.update e j a j' i = 0
            rw [Function.update_of_ne hne]
            exact he j' hj'P
        · show Submodule.span (ZMod 2) (Function.update e j a '' (↑(insert j P) : Set α)) = _
          have himg : Function.update e j a '' (↑P : Set α) = e '' (↑P : Set α) :=
            Set.image_congr (fun i hi => by
              have hne : i ≠ j := fun h => hjP (h ▸ Finset.mem_coe.1 hi)
              exact Function.update_of_ne hne _ _)
          rw [Finset.coe_insert, Set.image_insert_eq, Function.update_self,
            Submodule.span_insert, himg, sup_comm]
    · rw [ite_eq_right haj]
      have ha' : ∀ i, i ∉ js → a i = 0 := by
        intro i hi
        by_cases hij : i = j
        · rw [hij]
          exact not_not.1 haj
        · exact ha i (hnot i hij hi)
      exact ih hsorted' hupper' a ha'

/-- The table `echelon[]` after inserting the vectors `gs` in order (Q:32–39). -/
def buildTable (js : List α) (gs : List (α → ZMod 2)) : Finset α × (α → α → ZMod 2) :=
  gs.foldl (fun T g => insertRow T.1 T.2 js g) (∅, fun _ => 0)

theorem foldl_insertRow_spec {js : List α} (hsorted : js.Pairwise (· < ·))
    (hall : ∀ i, i ∈ js) (gs : List (α → ZMod 2)) :
    ∀ T : Finset α × (α → α → ZMod 2), IsEchelon T.1 T.2 →
      IsEchelon (gs.foldl (fun T g => insertRow T.1 T.2 js g) T).1
        (gs.foldl (fun T g => insertRow T.1 T.2 js g) T).2 ∧
      Submodule.span (ZMod 2) ((gs.foldl (fun T g => insertRow T.1 T.2 js g) T).2 ''
          (↑(gs.foldl (fun T g => insertRow T.1 T.2 js g) T).1 : Set α))
        = Submodule.span (ZMod 2) (T.2 '' (↑T.1 : Set α))
          ⊔ Submodule.span (ZMod 2) {g | g ∈ gs} := by
  induction gs with
  | nil =>
    intro T hT
    refine ⟨hT, ?_⟩
    simp
  | cons g gs ih =>
    intro T hT
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := insertRow_spec hT js hsorted (fun i hi => absurd (hall i) hi) g
      (fun i hi => absurd (hall i) hi)
    obtain ⟨h3, h4⟩ := ih (insertRow T.1 T.2 js g) h1
    refine ⟨h3, ?_⟩
    rw [h4, h2, sup_assoc, ← Submodule.span_union]
    congr 2
    ext y
    simp [List.mem_cons]

/-- **C7-R7, row-space test.**  Build the table by inserting the vectors `gs` (the rows of
`G`) one by one, then scan `x`: the scan returns `true` ("nontrivial") exactly when `x` is
not in the span of `gs`.  In particular a closed set is discarded as trivial only if it is
a stabilizer. -/
theorem nontrivial_iff_notMem_span {n : ℕ} (gs : List (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    scan (buildTable (List.finRange n) gs).1 (buildTable (List.finRange n) gs).2
        (List.finRange n) x = true ↔
      x ∉ Submodule.span (ZMod 2) {g | g ∈ gs} := by
  obtain ⟨h1, h2⟩ := foldl_insertRow_spec (List.pairwise_lt_finRange n) List.mem_finRange gs
    (∅, fun _ => 0) (fun j hj => absurd hj (Finset.notMem_empty j))
  have h3 := nontrivial_correct h1 x
  unfold buildTable
  rw [h3, h2]
  simp

end Echelon

/-! ## §7  Global rules: C7-R1 (thresholds), R4 (root choice), R18, R19, R20 -/

section Global

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

open Sector

/-- **C7-R18, hypothesis.**  If some rows of `H` partition the qubits (S4: a covering
class), the all-ones vector is a check; `even_wt_of_ones_check` then gives even weights. -/
theorem isCheck_ones_of_partition {ι : Type*} (row : ι → Finset Q) (T : Finset ι)
    (hpart : ∀ q, ∃ r ∈ T, q ∈ row r ∧ ∀ r' ∈ T, q ∈ row r' → r' = r) :
    IsCheck (kerOf row) (fun _ => 1) := by
  have e : (fun _ : Q => (1 : ZMod 2)) = ∑ r ∈ T, indicator (row r) := by
    funext q
    obtain ⟨r, hr, hq, huniq⟩ := hpart q
    rw [Finset.sum_apply, Finset.sum_eq_single r]
    · unfold indicator
      rw [ite_eq_left hq]
    · intro r' hr' hne
      unfold indicator
      rw [ite_eq_right (fun h => hne (huniq r' hr' h))]
    · intro h
      exact absurd hr h
  rw [e]
  exact isCheck_of_mem_rowSpace
    (Submodule.sum_mem _ (fun r _ => Submodule.subset_span ⟨r, rfl⟩))

/-- **C7-R18.**  With a covering class among the rows of `H`, excluding all logicals
through an even `W` gives `d ≥ W + 2` in that sector. -/
theorem excluded_succ_of_partition {C : Sector Q} {ι : Type*} (row : ι → Finset Q)
    (hK : C.K = kerOf row) (T : Finset ι)
    (hpart : ∀ q, ∃ r ∈ T, q ∈ row r ∧ ∀ r' ∈ T, q ∈ row r' → r' = r) {W : ℕ} (hW : Even W)
    (hex : C.Excluded W) : C.Excluded (W + 1) :=
  Sector.Excluded.succ_of_even hW hex (hK ▸ isCheck_ones_of_partition row T hpart)

/-- **C7-R20, different cutoffs.**  A shard run at a larger cutoff covers the smaller one
(shard 7 used cutoff 32 instead of 30). -/
theorem excluded_mono {C : Sector Q} {W W' : ℕ} (hWW' : W ≤ W') (h : C.Excluded W') :
    C.Excluded W :=
  fun v hv => lt_of_le_of_lt hWW' (h v hv)

theorem permute_indicator (π : Equiv.Perm Q) (s : Finset Q) :
    permute π (indicator s) = indicator (s.map π.toEmbedding) := by
  funext q
  simp [permute, indicator, Finset.mem_map_equiv]

theorem parityOn_map_permute (π : Equiv.Perm Q) (s : Finset Q) (v : Q → ZMod 2) :
    parityOn (s.map π.toEmbedding) (permute π v) = parityOn s v := by
  unfold parityOn
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl (fun q _ => permute_apply π v q)

/-- A permutation that maps the row set of `hx` onto the row set of `hz` maps `ker hx`
onto `ker hz`. -/
theorem permute_mem_kerOf {ι κ : Type*} {hx : ι → Finset Q} {hz : κ → Finset Q}
    (π : Equiv.Perm Q) (h1 : ∀ i, ∃ k, hz k = (hx i).map π.toEmbedding)
    (h2 : ∀ k, ∃ i, hz k = (hx i).map π.toEmbedding) (v : Q → ZMod 2) :
    permute π v ∈ kerOf hz ↔ v ∈ kerOf hx := by
  constructor
  · intro h i
    obtain ⟨k, hk⟩ := h1 i
    have h3 : parityOn (hz k) (permute π v) = 0 := h k
    rw [hk, parityOn_map_permute] at h3
    exact h3
  · intro h k
    obtain ⟨i, hi⟩ := h2 k
    show parityOn (hz k) (permute π v) = 0
    rw [hi, parityOn_map_permute]
    exact h i

/-- A permutation that maps every row of `hz` to a row of `hx` maps `span hz` into
`span hx`. -/
theorem permute_mem_rowSpace {ι κ : Type*} {hx : ι → Finset Q} {hz : κ → Finset Q}
    (π : Equiv.Perm Q) (h : ∀ k, ∃ i, hx i = (hz k).map π.toEmbedding) {v : Q → ZMod 2}
    (hv : v ∈ rowSpace hz) : permute π v ∈ rowSpace hx := by
  unfold rowSpace at hv
  induction hv using Submodule.span_induction with
  | mem x hxm =>
    obtain ⟨k, rfl⟩ := hxm
    obtain ⟨i, hi⟩ := h k
    rw [permute_indicator, ← hi]
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    have e : permute π (0 : Q → ZMod 2) = 0 := rfl
    rw [e]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have e : permute π (a + b) = permute π a + permute π b := rfl
    rw [e]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : permute π (c • a) = c • permute π a := rfl
    rw [e]
    exact Submodule.smul_mem _ c ha

/-- **C7-R19, sector exchange, in the form the scripts check it** (`memory/entries/0009_code7/tools/validate.py:10–12`):
a qubit permutation `π` that maps the row set of `hx` onto the row set of `hz` and the row
set of `hz` onto the row set of `hx` carries an exclusion for the Z sector
(`K = ker hx`, `S = span hz`) to the X sector (`K = ker hz`, `S = span hx`). -/
theorem excluded_of_row_exchange {ι κ : Type*} (hx : ι → Finset Q) (hz : κ → Finset Q)
    (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0)
    (comm' : ∀ k i, parityOn (hz k) (indicator (hx i)) = 0) (π : Equiv.Perm Q)
    (hxz1 : ∀ i, ∃ k, hz k = (hx i).map π.toEmbedding)
    (hxz2 : ∀ k, ∃ i, hz k = (hx i).map π.toEmbedding)
    (hzx1 : ∀ k, ∃ i, hx i = (hz k).map π.toEmbedding)
    (hzx2 : ∀ i, ∃ k, hx i = (hz k).map π.toEmbedding) {W : ℕ}
    (h : (Sector.ofChecks hx hz comm).Excluded W) : (Sector.ofChecks hz hx comm').Excluded W := by
  refine Sector.Excluded.of_exchange π (fun v => permute_mem_kerOf π hxz1 hxz2 v) (fun v => ?_) h
  constructor
  · intro hv
    have hback : ∀ i, ∃ k, hz k = (hx i).map π.symm.toEmbedding := by
      intro i
      obtain ⟨k, hk⟩ := hzx2 i
      refine ⟨k, ?_⟩
      rw [hk]
      ext q
      simp [Finset.mem_map_equiv]
    have h3 := permute_mem_rowSpace π.symm hback hv
    rwa [permute_symm_permute] at h3
  · intro hv
    exact permute_mem_rowSpace π hzx1 hv

/-- **C7-R4 (a), the root choice composes with the tie-break.**  `G` is a set of symmetries
closed under composition (the translations), each preserving the tie-break `ρ`; `seed i`
is the list of triangle seeds in the order of their orbit index.  If every logical has a
translate containing some seed (C7-R1 to R3), then there is a logical of weight `≤ W` that
is a lexicographic minimum, contains `seed i`, and has no translate containing a seed of
smaller index — the condition under which the program bans the triangles of rank `< i`
(P:188–191). -/
theorem exists_lexMin_least_seed {C : Sector Q} (ρ : (Q → ZMod 2) → ℕ)
    (G : Set (Equiv.Perm Q)) (hG : ∀ σ ∈ G, C.IsAut σ)
    (hmul : ∀ σ ∈ G, ∀ σ' ∈ G, σ' * σ ∈ G)
    (hρ : ∀ σ ∈ G, ∀ x, ρ (permute σ x) = ρ x) (seed : ℕ → Finset Q)
    (hseed : ∀ v, C.IsLogical v → ∃ i, ∃ σ ∈ G, seed i ⊆ supp (permute σ v)) {W : ℕ}
    (h : ∃ w, C.IsLogical w ∧ wt w ≤ W) :
    ∃ v i, C.IsCostMin (lexCost ρ) v ∧ wt v ≤ W ∧ seed i ⊆ supp v ∧
      ∀ i', i' < i → ∀ σ ∈ G, ¬ seed i' ⊆ supp (permute σ v) := by
  classical
  obtain ⟨v, hv, ⟨i, hi1, hi2⟩, hw⟩ := exists_lexMin_normalized (C := C) ρ G hG hρ
    (fun v => ∃ i, seed i ⊆ supp v ∧
      ∀ i', i' < i → ∀ σ ∈ G, ¬ seed i' ⊆ supp (permute σ v))
    (by
      intro v hv
      have hex := hseed v hv
      obtain ⟨σ, hσ, hsub⟩ := Nat.find_spec hex
      refine ⟨σ, hσ, Nat.find hex, hsub, fun i' hi' σ' hσ' hsub' => ?_⟩
      apply Nat.find_min hex hi'
      exact ⟨σ' * σ, hmul σ hσ σ' hσ', by rw [permute_mul]; exact hsub'⟩)
    h
  exact ⟨v, i, hv, hw, hi1, hi2⟩

/-- **C7-R1, the Moore thresholds used by the polygon programs** (P:126–133), from the
shared Moore bound: a simple graph with all degrees `≥ 4` has a cycle of length `≤ 3`,
`≤ 4`, `≤ 5`, `≤ 6` when it has at most 7, 16, 25, 52 vertices, and cannot have fewer than
5 vertices.  `gmax = 6` at `W = 30` and `W = 32`. -/
theorem moore_thresholds {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, 4 ≤ G.degree v) :
    5 ≤ Fintype.card V ∧
    (Fintype.card V ≤ 7 → ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ 3) ∧
    (Fintype.card V ≤ 16 → ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ 4) ∧
    (Fintype.card V ≤ 25 → ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ 5) ∧
    (Fintype.card V ≤ 52 → ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hlt
    obtain ⟨x, c, hc, hlen⟩ := Moore.exists_cycle_le_of_card_lt_quartic_odd (h := 1) hdeg
      (by norm_num; omega)
    have := hc.three_le_length
    omega
  · intro hcard
    obtain ⟨x, c, hc, hlen⟩ := Moore.exists_cycle_lt_of_card_lt_quartic_even (h := 2) hdeg
      (by norm_num; omega)
    exact ⟨x, c, hc, by omega⟩
  · intro hcard
    obtain ⟨x, c, hc, hlen⟩ := Moore.exists_cycle_le_of_card_lt_quartic_odd (h := 2) hdeg
      (by norm_num; omega)
    exact ⟨x, c, hc, by omega⟩
  · intro hcard
    obtain ⟨x, c, hc, hlen⟩ := Moore.exists_cycle_lt_of_card_lt_quartic_even (h := 3) hdeg
      (by norm_num; omega)
    exact ⟨x, c, hc, by omega⟩
  · intro hcard
    obtain ⟨x, c, hc, hlen⟩ := Moore.exists_cycle_le_of_card_lt_quartic_odd (h := 3) hdeg
      (by norm_num; omega)
    exact ⟨x, c, hc, by omega⟩

end Global

/-! ## §8  C7-R3 — the recursion `polygons` finds every polygon

A model of the recursion P:102–125 as an inductive predicate, its completeness for a given
vertex filter (`polygon_emitted`), and the distance part of that filter (`polygon_dist_le`).
Not covered: the translation of a polygon to a start vertex with `t = 0` in its lowest
fibre, and `canonical` (P:90–100); see `Code07_Open.lean` for the statement left open. -/

section Polygons

variable {ι Q : Type*} [DecidableEq Q]

/-- A polygon of length `k` (catalogue, section 2): qubits `q 0, …, q (k-1)` and rows
`c 0, …, c (k-1)`, all distinct, with `c i ∋ q i, q (i+1)` (indices modulo `k`), such that
no row contains two of the qubits except `c i ⊇ {q i, q (i+1)}`.  (The catalogue numbers
the rows `c_1 … c_k` with `c_i ∋ q_{i-1}, q_i`.) -/
structure IsPolygon (rows : ι → Finset Q) (k : ℕ) (q : ℕ → Q) (c : ℕ → ι) : Prop where
  three : 3 ≤ k
  inj : ∀ i, i < k → ∀ j, j < k → q i = q j → i = j
  rows_inj : ∀ i, i < k → ∀ j, j < k → c i = c j → i = j
  mem_left : ∀ i, i < k → q i ∈ rows (c i)
  mem_right : ∀ i, i < k → q ((i + 1) % k) ∈ rows (c i)
  only : ∀ r, ∀ i, i < k → ∀ j, j < k → i ≠ j → q i ∈ rows r → q j ∈ rows r →
    (r = c i ∧ j = (i + 1) % k) ∨ (r = c j ∧ i = (j + 1) % k)

/-- **The acceptance test of P:109–113 along a polygon.**  Let `q i` (`1 ≤ i < k`) be
appended to the path `q 0, …, q (i-1)` through the row `c (i-1)`.  A row `a ≠ c (i-1)`
through `q i` that contains an earlier path vertex `q j` exists only at the closing step:
then `i = k − 1`, the earlier vertex is the root `q 0`, and `a = c (k-1)`. -/
theorem IsPolygon.step_rows {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) {i j : ℕ} (hi1 : 1 ≤ i) (hi : i < k) (hji : j < i) {a : ι}
    (ha : a ≠ c (i - 1)) (hqi : q i ∈ rows a) (hqj : q j ∈ rows a) :
    i = k - 1 ∧ j = 0 ∧ a = c (k - 1) := by
  rcases h.only a i hi j (by omega) (by omega) hqi hqj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hlt : i + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    · have hik : i + 1 = k := by omega
      rw [hik, Nat.mod_self] at h2
      have e : i = k - 1 := by omega
      exact ⟨e, h2, by rw [← e]; exact h1⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at h2
    have e : j = i - 1 := by omega
    rw [e] at h1
    exact absurd h1 ha

/-- **Model of the recursion `polygons` (P:102–125).**  `Reach rows adm gmax root p last`:
the search started at `root` has reached the path `p` (most recent vertex first), the last
step having used the row `last` (`lastCheck`).  `adm size x` stands for the part of the
vertex filter that does not depend on the path: the fibre of `x` is not below that of the
root and `size + 1 + max(0, dist[x] − 1) ≤ gmax` (P:105, P:107), `size` the number of path
vertices before `x`.  A step appends `x` when it is new, differs from the root, lies with
the tail on a row `c ≠ lastCheck`, no other row of `x` contains a path vertex (neither `bad`
nor `end`, P:109–113), and the recursion condition `size + 1 < gmax` of P:118 holds. -/
inductive Reach (rows : ι → Finset Q) (adm : ℕ → Q → Prop) (gmax : ℕ) (root : Q) :
    List Q → Option ι → Prop
  | start : Reach rows adm gmax root [root] none
  | step {p : List Q} {tail : Q} {last : Option ι} (c : ι) (x : Q) :
      Reach rows adm gmax root (tail :: p) last →
      last ≠ some c → tail ∈ rows c → x ∈ rows c →
      x ≠ root → x ∉ tail :: p → adm (p.length + 1) x →
      (∀ a, x ∈ rows a → a ≠ c → ∀ y ∈ tail :: p, y ∉ rows a) →
      p.length + 2 < gmax →
      Reach rows adm gmax root (x :: tail :: p) (some c)

/-- A seed is recorded (P:116–117): the last vertex `x` passes the same vertex tests, and
exactly one further row `a` of `x` meets the path (`end`); that row passes through the root,
contains exactly one path vertex, and the path has at least two vertices
(`size<2||!atRoot||counts[a]!=1||end` is false, P:112). -/
def Emitted (rows : ι → Finset Q) (adm : ℕ → Q → Prop) (gmax : ℕ) (root : Q)
    (S : Finset Q) : Prop :=
  ∃ (p : List Q) (tail : Q) (last : Option ι) (c : ι) (x : Q) (a : ι),
    Reach rows adm gmax root (tail :: p) last ∧ last ≠ some c ∧ tail ∈ rows c ∧ x ∈ rows c ∧
    x ≠ root ∧ x ∉ tail :: p ∧ adm (p.length + 1) x ∧
    x ∈ rows a ∧ a ≠ c ∧ root ∈ rows a ∧ (∀ y ∈ tail :: p, y ∈ rows a → y = root) ∧
    (∀ a', x ∈ rows a' → a' ≠ c → a' ≠ a → ∀ y ∈ tail :: p, y ∉ rows a') ∧
    2 ≤ p.length + 1 ∧ S = (x :: tail :: p).toFinset

/-- `below q n = [q (n-1), …, q 0]`. -/
def below (q : ℕ → Q) : ℕ → List Q
  | 0 => []
  | n + 1 => q n :: below q n

theorem mem_below {q : ℕ → Q} {n : ℕ} {y : Q} : y ∈ below q n ↔ ∃ j, j < n ∧ y = q j := by
  induction n with
  | zero => simp [below]
  | succ n ih =>
    rw [below, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hjn : j = n
      · left
        rw [h, hjn]
      · right
        exact ⟨j, by omega, h⟩

theorem length_below (q : ℕ → Q) (n : ℕ) : (below q n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [below, List.length_cons, ih]

theorem toFinset_below (q : ℕ → Q) (n : ℕ) :
    (below q n).toFinset = (Finset.range n).image q := by
  ext y
  rw [List.mem_toFinset, mem_below, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, Finset.mem_range.2 hj, h.symm⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, Finset.mem_range.1 hj, h.symm⟩

/-- `lastCheck` after reaching `q i`: none at the root, else the row `c (i-1)`. -/
def lastRow (c : ℕ → ι) : ℕ → Option ι
  | 0 => none
  | i + 1 => some (c i)

/-- The recursion follows the polygon up to its last-but-one vertex. -/
theorem IsPolygon.reach {rows : ι → Finset Q} {adm : ℕ → Q → Prop} {gmax k : ℕ} {q : ℕ → Q}
    {c : ℕ → ι} (h : IsPolygon rows k q c) (hk : k ≤ gmax)
    (hadm : ∀ i, 1 ≤ i → i < k → adm i (q i)) :
    ∀ i, i + 2 ≤ k → Reach rows adm gmax (q 0) (q i :: below q i) (lastRow c i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact Reach.start
  | succ i ih =>
    intro hi
    have hR := ih (by omega)
    refine Reach.step (c i) (q (i + 1)) hR ?_ (h.mem_left i (by omega)) ?_ ?_ ?_ ?_ ?_ ?_
    · cases i with
      | zero => simp [lastRow]
      | succ i' =>
        show some (c i') ≠ some (c (i' + 1))
        intro heq
        have := h.rows_inj i' (by omega) (i' + 1) (by omega) (Option.some.inj heq)
        omega
    · have h1 := h.mem_right i (by omega)
      rwa [Nat.mod_eq_of_lt (by omega)] at h1
    · intro heq
      have := h.inj (i + 1) (by omega) 0 (by omega) heq
      omega
    · intro hmem
      obtain ⟨j, hj, hjq⟩ := mem_below.1 (show q (i + 1) ∈ below q (i + 1) from hmem)
      have := h.inj (i + 1) (by omega) j (by omega) hjq
      omega
    · rw [length_below]
      exact hadm (i + 1) (by omega) (by omega)
    · intro a hqa hac y hy hya
      obtain ⟨j, hj, rfl⟩ := mem_below.1 (show y ∈ below q (i + 1) from hy)
      obtain ⟨h1, -, -⟩ := h.step_rows (i := i + 1) (j := j) (by omega) (by omega) hj
        (a := a) hac hqa hya
      omega
    · rw [length_below]
      omega

/-- **C7-R3, completeness of the recursion.**  Every polygon of length `k ≤ gmax` whose
vertices pass the vertex filter (`adm i (q i)`, `i` the number of vertices before `q i`) is
recorded by the search started at its vertex `q 0`. -/
theorem polygon_emitted {rows : ι → Finset Q} {adm : ℕ → Q → Prop} {gmax k : ℕ} {q : ℕ → Q}
    {c : ℕ → ι} (hpoly : IsPolygon rows k q c) (hk : k ≤ gmax)
    (hadm : ∀ i, 1 ≤ i → i < k → adm i (q i)) :
    Emitted rows adm gmax (q 0) ((Finset.range k).image q) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by have := hpoly.three; omega⟩
  have hR := hpoly.reach hk hadm (n + 1) (by omega)
  have hpath : ∀ y, y ∈ q (n + 1) :: below q (n + 1) → ∃ j, j < n + 2 ∧ y = q j :=
    fun y hy => mem_below.1 (show y ∈ below q (n + 2) from hy)
  have hne : c (n + 2) ≠ c (n + 1) := by
    intro heq
    have := hpoly.rows_inj (n + 2) (by omega) (n + 1) (by omega) heq
    omega
  refine ⟨below q (n + 1), q (n + 1), lastRow c (n + 1), c (n + 1), q (n + 2), c (n + 2), hR,
    ?_, hpoly.mem_left (n + 1) (by omega), ?_, ?_, ?_, ?_, hpoly.mem_left (n + 2) (by omega),
    hne, ?_, ?_, ?_, ?_, ?_⟩
  · show some (c n) ≠ some (c (n + 1))
    intro heq
    have := hpoly.rows_inj n (by omega) (n + 1) (by omega) (Option.some.inj heq)
    omega
  · have h1 := hpoly.mem_right (n + 1) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at h1
  · intro heq
    have := hpoly.inj (n + 2) (by omega) 0 (by omega) heq
    omega
  · intro hmem
    obtain ⟨j, hj, hjq⟩ := hpath _ hmem
    have := hpoly.inj (n + 2) (by omega) j (by omega) hjq
    omega
  · rw [length_below]
    exact hadm (n + 2) (by omega) (by omega)
  · have h1 := hpoly.mem_right (n + 2) (by omega)
    rwa [Nat.mod_self] at h1
  · intro y hy hya
    obtain ⟨j, hj, rfl⟩ := hpath y hy
    obtain ⟨-, h2, -⟩ := hpoly.step_rows (i := n + 2) (j := j) (by omega) (by omega) hj
      (a := c (n + 2)) hne (hpoly.mem_left (n + 2) (by omega)) hya
    rw [h2]
  · intro a' hqa hac haa y hy hya
    obtain ⟨j, hj, rfl⟩ := hpath y hy
    obtain ⟨-, -, h3⟩ := hpoly.step_rows (i := n + 2) (j := j) (by omega) (by omega) hj
      (a := a') hac hqa hya
    exact haa h3
  · rw [length_below]
    omega
  · rw [← toFinset_below]
    rfl

/-- The collinearity graph (`neighbors`, P:73–74): two different qubits on a common row. -/
def collin (rows : ι → Finset Q) : SimpleGraph Q where
  Adj x y := x ≠ y ∧ ∃ r, x ∈ rows r ∧ y ∈ rows r
  symm := ⟨by
    rintro x y ⟨h1, r, h2, h3⟩
    exact ⟨h1.symm, r, h3, h2⟩⟩
  loopless := ⟨by
    rintro x ⟨h, -⟩
    exact h rfl⟩

/-- **C7-R3, the distance filter (P:107).**  Along a polygon the rest of the polygon is a
path back to the root, so the graph distance from `q i` to the root is at most `k − i`;
hence `i + 1 + max(0, dist − 1) ≤ k ≤ gmax` and the vertex is not skipped. -/
theorem polygon_dist_le {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < k) :
    (collin rows).dist (q i) (q 0) ≤ k - i ∧
      i + 1 + max 0 ((collin rows).dist (q i) (q 0) - 1) ≤ k := by
  have hk := h.three
  have hadj : ∀ j, j + 1 < k → (collin rows).Adj (q j) (q (j + 1)) := by
    intro j hj
    refine ⟨fun heq => ?_, c j, h.mem_left j (by omega), ?_⟩
    · have := h.inj j (by omega) (j + 1) hj heq
      omega
    · have h1 := h.mem_right j (by omega)
      rwa [Nat.mod_eq_of_lt hj] at h1
  have hlast : (collin rows).Adj (q (k - 1)) (q 0) := by
    refine ⟨fun heq => ?_, c (k - 1), h.mem_left (k - 1) (by omega), ?_⟩
    · have := h.inj (k - 1) (by omega) 0 (by omega) heq
      omega
    · have h1 := h.mem_right (k - 1) (by omega)
      have e : k - 1 + 1 = k := by omega
      rwa [e, Nat.mod_self] at h1
  have hwalk : ∀ d, 1 ≤ d → d < k →
      ∃ w : (collin rows).Walk (q (k - d)) (q 0), w.length = d := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
      intro _ hd
      by_cases hd0 : d = 0
      · subst hd0
        exact ⟨SimpleGraph.Walk.cons hlast SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, hw⟩ := ih (by omega) (by omega)
        have h2 := hadj (k - (d + 1)) (by omega)
        have e : k - (d + 1) + 1 = k - d := by omega
        rw [e] at h2
        exact ⟨SimpleGraph.Walk.cons h2 w, by rw [SimpleGraph.Walk.length_cons, hw]⟩
  have e : k - (k - i) = i := by omega
  have hdist : (collin rows).dist (q i) (q 0) ≤ k - i := by
    obtain ⟨w', hw'⟩ : ∃ w' : (collin rows).Walk (q i) (q 0), w'.length = k - i := by
      have := hwalk (k - i) (by omega) (by omega)
      rwa [e] at this
    exact hw' ▸ SimpleGraph.dist_le w'
  refine ⟨hdist, ?_⟩
  omega

end Polygons

end QEDVerify.Code07

/-! ## Axiom audit — expected: only `propext`, `Classical.choice`, `Quot.sound` -/

section Audit
open QEDVerify.Code07

#print axioms IsQuotaOrigin.cycle_lemma
#print axioms IsQuotaOrigin.quota
#print axioms IsQuotaOrigin.next_eq_zero
#print axioms IsQuotaOrigin.unique
#print axioms cycle_lemma_of_origin
#print axioms cycle_lemma_zmod
#print axioms exists_translate_anchored
#print axioms Anchored.quota
#print axioms even_occ_of_mem_kerOf
#print axioms quota_le_iff
#print axioms card_anchorMasks
#print axioms anchor_mem_anchorMasks
#print axioms zero_quota_row_empty
#print axioms charged_le_pairs
#print axioms charged_prefix_le
#print axioms saturated_prefix
#print axioms saturated_even_row_closed
#print axioms saturated_odd_row
#print axioms flip_bound
#print axioms flip_ban
#print axioms exists_lexMin_anchored
#print axioms code7_exists_lexMin_anchored
#print axioms card_add_card_sdiff_le
#print axioms outside_budget
#print axioms class_bound
#print axioms shared_savings
#print axioms completion_parity
#print axioms IsOddCut.odd_inter
#print axioms clean_isOddCut
#print axioms erasureCut_sound
#print axioms erasureCut_isOddCut
#print axioms label_identity
#print axioms labels_annihilate
#print axioms peeling_dichotomy
#print axioms fewExtra_budget_zero
#print axioms fewExtra_budget_one
#print axioms fewExtra_budget_two
#print axioms fewExtra_sound
#print axioms fewExtra_unsound_three
#print axioms labelTest_sound
#print axioms labelTest_target
#print axioms nontrivial_iff_notMem_span
#print axioms isCheck_ones_of_partition
#print axioms excluded_succ_of_partition
#print axioms excluded_mono
#print axioms excluded_of_row_exchange
#print axioms exists_lexMin_least_seed
#print axioms moore_thresholds
#print axioms polygon_emitted
#print axioms polygon_dist_le

end Audit
