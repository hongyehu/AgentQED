/-
End-to-end distance certificates for code3 and code5, tied to the input files.

## What is claimed

* code3 is the CSS code stored in `verification/lean/data/code3.json` (295058 bytes):
  7938 qubits, 3969 X-checks (`"hx"`), 3969 Z-checks (`"hz"`).
  **d_Z = d_X = 32**: every nontrivial logical operator of Z type and of X type acts on at
  least 32 qubits (`code3_dZ_ge`, `code3_dX_ge`), and operators on exactly 32 qubits exist
  (`code3_attained`, `code3_attained_X`; in one statement `code3_dZ_eq`, `code3_dX_eq`).
* code5 is the CSS code stored in `verification/lean/data/code5.json` (569215 bytes):
  14450 qubits, 7225 X-checks, 7225 Z-checks.
  **d_Z = d_X = 40** (`code5_dZ_ge`, `code5_dX_ge`, `code5_attained`, `code5_attained_X`,
  `code5_dZ_eq`, `code5_dX_eq`).
* The supports in `data/code3_answer.json` and `data/code5_answer.json` are Z-type
  logical operators of these codes, of weight 32 and 40 (`code3_witness`, `code5_witness`).

The final theorems have no hypothesis and no `sorry`.

## What the words mean (`Basic.lean`)

A check is a set of qubits (a row of the file).  A Z-type operator is a vector
`v : qubits → ZMod 2` (1 on its support); `wt v` is the size of the support.  It has *zero
syndrome* if it meets every X-check in an even number of qubits (`v ∈ kerOf hx`), and it is a
*stabilizer* if it is a sum of Z-checks (`v ∈ rowSpace hz`).  It is a nontrivial *logical*
operator if it has zero syndrome and is not a stabilizer.  This is
`(Sector.ofChecks hx hz comm).IsLogical v`; for X-type operators exchange `hx` and `hz`.
`comm` is the proof that the X-checks and the Z-checks commute; it is proved here for the
two files (`comm3`, `comm5`), not assumed.  The distance of a sector is the least weight of a
logical; `IsMinLogical v` says `v` is a logical of least weight.

## How the statements are tied to the files

`code3Json` is the text of `data/code3.json`, embedded at compile time
(`include_str "../data/code3.json"`).  `file3 := loadCode code3Json` is what Lean's JSON
parser (`Lean.Json.parse`) reads from it: the number `"n"` and the lists of rows `"hx"`,
`"hz"`, each row a list of zero-based qubit numbers.  The checks are
`hx3 t := rowSet 7938 (row t of "hx")`, one for each row `t` of the file, where
`rowSet N l` is the set of qubits `q : Fin N` whose number `q.val` occurs in `l`; likewise
`hz3`.  The qubit type is `Fin 7938`, and `q.val` is the qubit number used in the file.
`code3_file` records that `"n"` is 7938, that there are 3969 + 3969 rows, that no row repeats
a qubit and that every entry is below 7938 (so `rowSet` loses nothing).  The same for code5
with `file5`, `hx5`, `hz5`, `Fin 14450`, `code5_file`.

## What is computed, and where

1. `factorCheck63`, `factorCheck85` (Lean kernel, `decide +kernel`).  The minimum weight of
   the classical factor code.  A word `x` on `ZMod m` in the kernel of the circulant
   `{0, 1, k}` satisfies `x (i+k) = x i + x (i+1)`.  Written on the `m + k` positions
   `0 … m+k-1` (one period and `k` more) it is therefore determined by its first `k` entries
   (`eq_of_isRec`), and it is a sum of some of the `k` words of `basis`: the solutions of
   the recurrence on these positions whose first `k` entries are a unit vector.  The
   enumeration runs over all `2^k` such sums — 64 words for (m, k) = (63, 6), 65536 words for
   (85, 16) — keeps the nonzero ones that are `m`-periodic and checks that each has at least
   `d` ones in a period (`d` = 32, 40).  `trinomial_min_weight` is the proof that this bounds
   every nonzero kernel word.
   Result: `factor63_min_weight`, `factor85_min_weight`.  A kernel word of weight exactly
   `d` is written down (`supp63`, `supp85`) and checked: `factor63_attained`,
   `factor85_attained`.
2. `file3_check`, `file5_check` (`native_decide`).  The file is the product code of
   `Code03.lean`: there are `m²` rows in `"hx"` and in `"hz"`; row number `m·i + j` of `"hx"`
   is, as a set, `chk(i,j) = {(0,i+a,j) : a ∈ F} ∪ {(1,i,j−a) : a ∈ F}` and row number
   `m·i + j` of `"hz"` is `bnd(i,j) = {(0,i,j+a) : a ∈ F} ∪ {(1,i−a,j) : a ∈ F}`, where
   `(b,i,j)` is qubit number `b·m² + m·i + j`, indices are modulo `m`, and `F = {0,1,6}`,
   `m = 63` (code3), `F = {0,1,16}`, `m = 85` (code5).  `modelZ_of_fileCheck` and
   `modelX_of_fileCheck` turn this into the hypotheses `IsProductModel …` of
   `Code03.code3_distance` / `code5_distance`, for both sectors.
3. `witness3_check`, `witness5_check` (`native_decide`), only for `code3_witness`,
   `code5_witness`: the answer's support `W` has `d` distinct qubits, meets every row of
   `"hx"` evenly, and an explicit set `U` (`supp63`, `supp85` read as qubit numbers) meets
   every row of `"hz"` evenly and `W` in an odd number of qubits; so `W` is not a sum of
   Z-checks (`isLogical_of_dual`).
4. `code3_file`, `code5_file` (`native_decide`): the facts about the files listed above.
   Not used by any other theorem.

Everything else is ordinary proof: the hypergraph-product distance bound, attainment and
the treatment of both sectors are `Code03.lean` (general, no computation).

## What is trusted

* For every statement: the Lean kernel, the definitions in `Basic.lean` (what "logical"
  means), and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`.
* For the theorems under 2–4, in addition: Lean's compiler and runtime, which evaluate a
  Boolean with compiled code (the kernel does not re-check the result); the code evaluated
  includes Lean's JSON parser.  In this version of Lean (4.36) `native_decide` records the
  outcome as an axiom named after the theorem —
  `file3_check._native.native_decide.ax_1_1`, and the same for `file5_check`,
  `witness3_check`, `witness5_check`, `code3_file`, `code5_file` — each stating exactly
  "this Boolean is `true`".  (Earlier versions used the single axiom `Lean.ofReduceBool`; it
  no longer exists.)  The `#print axioms` lines at the end of the file show which final
  theorem depends on which of them: the distance theorems of code3 depend on `file3_check`
  only, those of code5 on `file5_check` only.
* That `include_str` embeds the intended input files.  Lean checks the byte count,
  the value of `"n"` and every row of `"hx"`
  and `"hz"` (`code3_file`, `file3_check`; `code5_file`, `file5_check`) — if the file were
  not exactly this product code, row by row, this file would not compile.  The fields
  `"schema"`, `"name"`, `"meta"` are not read.
* That the JSON parser returns what the file says.  `hx3`, `hz3`, `hx5`, `hz5` are *defined*
  as the parser's output, so a parser error would change which code the theorems are about,
  not their truth.

Not covered here: that the agent's programs are correct.  The certificate does not use them.
-/
import QEDVerify.Code03

set_option linter.unusedSectionVars false

namespace QEDVerify.Cert03

open Finset Matrix
open QEDVerify.Code03

/-! ## 1. Factor codes: kernel of a trinomial circulant -/

section Factor

/-- `w` (a word written in binary, bit `i` = entry `i`) satisfies the recurrence
`w[i+k] = w[i] + w[i+1]` for all `i < L`, i.e. on the window of bits `0 … L+k-1`. -/
def IsRec (k L w : ℕ) : Prop :=
  ∀ i, i < L → w.testBit (i + k) = (w.testBit i ^^ w.testBit (i + 1))

theorem isRec_zero (k L : ℕ) : IsRec k L 0 := by
  intro i _
  simp

theorem isRec_xor {k L a b : ℕ} (ha : IsRec k L a) (hb : IsRec k L b) :
    IsRec k L (a ^^^ b) := by
  intro i hi
  simp only [Nat.testBit_xor, ha i hi, hb i hi]
  generalize a.testBit i = p
  generalize a.testBit (i + 1) = q
  generalize b.testBit i = r
  generalize b.testBit (i + 1) = s
  revert p q r s
  decide

/-- **Reduction lemma.**  A word on `L + k` bits that satisfies the recurrence is determined
by its first `k` bits (`k ≥ 2`). -/
theorem eq_of_isRec {k L a b : ℕ} (hk : 2 ≤ k) (ha : IsRec k L a) (hb : IsRec k L b)
    (hal : a < 2 ^ (L + k)) (hbl : b < 2 ^ (L + k))
    (hlow : ∀ i, i < k → a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h1 : i < k
    · exact hlow i h1
    · by_cases h2 : i < L + k
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
        rw [ha i' (by omega), hb i' (by omega), ih i' (by omega), ih (i' + 1) (by omega)]
      · have hp : 2 ^ (L + k) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hal hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hbl hp)]

/-- Evaluate the number `w`, then continue with it.  Logically `force w f = f w`; it only
fixes the order of evaluation (the kernel evaluates lazily). -/
def force {α : Type} (w : ℕ) (f : ℕ → α) : α :=
  match w with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq {α : Type} (w : ℕ) (f : ℕ → α) : force w f = f w := by
  cases w <;> rfl

/-- Evaluate every entry of a list, then continue with it. -/
def forceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | w :: ws, f => force w fun w' => forceList ws fun ws' => f (w' :: ws')

theorem forceList_eq {α : Type} (l : List ℕ) (f : List ℕ → α) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons w ws ih => rw [forceList, force_eq, ih]

/-- `allXor p ws acc`: the test `p` succeeds on `acc + s` for every sum `s` of a subfamily of
`ws` (`+` is bitwise XOR).  `2 ^ ws.length` evaluations of `p`. -/
def allXor (p : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], acc => p acc
  | w :: ws, acc => allXor p ws acc && force (acc ^^^ w) (allXor p ws)

/-- `acc` plus the words `ws[t]` with `c (j + t)` set. -/
def xorSel (c : ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | j, w :: ws, acc => xorSel c (j + 1) ws (if c j then acc ^^^ w else acc)

theorem allXor_xorSel (p : ℕ → Bool) (c : ℕ → Bool) :
    ∀ (ws : List ℕ) (j acc : ℕ), allXor p ws acc = true → p (xorSel c j ws acc) = true := by
  intro ws
  induction ws with
  | nil =>
    intro j acc h
    exact h
  | cons w ws ih =>
    intro j acc h
    rw [allXor, force_eq, Bool.and_eq_true] at h
    rw [xorSel]
    by_cases hc : c j = true
    · rw [ite_eq_left hc]
      exact ih _ _ h.2
    · rw [ite_eq_right hc]
      exact ih _ _ h.1

/-- `basisOK m k j ws`: the words of `ws` are below `2^(m+k)`, satisfy the recurrence on the
window of `m + k` bits, and the first `k` bits of the `t`-th word are the unit vector
`e_(j+t)`. -/
def basisOK (m k : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, w :: ws =>
    decide (w < 2 ^ (m + k)) &&
      ((List.range m).all fun i => w.testBit (i + k) == (w.testBit i ^^ w.testBit (i + 1))) &&
      ((List.range k).all fun i => w.testBit i == decide (i = j)) &&
      basisOK m k (j + 1) ws

theorem xorSel_props (k L : ℕ) (c : ℕ → Bool) :
    ∀ (ws : List ℕ) (j acc : ℕ), basisOK L k j ws = true →
      IsRec k L acc → acc < 2 ^ (L + k) →
      IsRec k L (xorSel c j ws acc) ∧ xorSel c j ws acc < 2 ^ (L + k) ∧
        ∀ i, i < k → (xorSel c j ws acc).testBit i =
          (acc.testBit i ^^ (decide (j ≤ i ∧ i < j + ws.length) && c i)) := by
  intro ws
  induction ws with
  | nil =>
    intro j acc _ h1 h2
    refine ⟨h1, h2, fun i _ => ?_⟩
    have e : ¬(j ≤ i ∧ i < j + ([] : List ℕ).length) := by
      rw [List.length_nil]
      omega
    rw [xorSel, decide_eq_false e, Bool.false_and, Bool.xor_false]
  | cons w ws ih =>
    intro j acc hws h1 h2
    simp only [basisOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at hws
    obtain ⟨⟨⟨hw2, hw1⟩, hw3⟩, hws'⟩ := hws
    have hw1' : IsRec k L w := hw1
    rw [xorSel]
    by_cases hc : c j = true
    · rw [ite_eq_left hc]
      obtain ⟨r1, r2, r3⟩ := ih (j + 1) (acc ^^^ w) hws' (isRec_xor h1 hw1')
        (Nat.xor_lt_two_pow h2 hw2)
      refine ⟨r1, r2, fun i hi => ?_⟩
      rw [r3 i hi, Nat.testBit_xor, hw3 i hi]
      by_cases hij : i = j
      · subst hij
        simp [hc]
      · have e : (j + 1 ≤ i ∧ i < j + 1 + ws.length) ↔ (j ≤ i ∧ i < j + (w :: ws).length) := by
          rw [List.length_cons]
          omega
        rw [decide_eq_false hij, Bool.xor_false, decide_eq_decide.2 e]
    · rw [ite_eq_right hc]
      obtain ⟨r1, r2, r3⟩ := ih (j + 1) acc hws' h1 h2
      refine ⟨r1, r2, fun i hi => ?_⟩
      rw [r3 i hi]
      by_cases hij : i = j
      · subst hij
        simp [hc]
      · have e : (j + 1 ≤ i ∧ i < j + 1 + ws.length) ↔ (j ≤ i ∧ i < j + (w :: ws).length) := by
          rw [List.length_cons]
          omega
        rw [decide_eq_decide.2 e]

/-- Number of set bits among bits `0 … m-1`. -/
def popcount (m w : ℕ) : ℕ := (List.range m).countP fun i => w.testBit i

/-- The test applied to each candidate word `w` on `m + k` bits: `w` is zero, or it is not
`m`-periodic (bits `m … m+k-1` differ from bits `0 … k-1`), or it has at least `d` set bits
among the first `m`. -/
def leafOK (m k d w : ℕ) : Bool :=
  w == 0 || (w >>> m != w % 2 ^ k) || decide (d ≤ popcount m w)

/-- Extend a word by the recurrence: for `i = i₀, i₀+1, …` (`n` steps) set bit `i + k` to
`bit i + bit (i+1)`. -/
def extend (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, w => w
  | n + 1, i, w =>
    force (if (w.testBit i ^^ w.testBit (i + 1)) = true then w ||| 2 ^ (i + k) else w)
      (extend k n (i + 1))

/-- The `k` solutions of the recurrence on `m + k` bits that start with a unit vector. -/
def basis (m k : ℕ) : List ℕ := (List.range k).map fun j => extend k m 0 (2 ^ j)

/-- **The enumeration.**  Every sum of a subfamily of `basis m k` (these are all the
solutions of the recurrence `w[i+k] = w[i] + w[i+1]` on `m + k` bits: `2^k` words) that is
nonzero and `m`-periodic has at least `d` ones in a period. -/
def factorCheck (m k d : ℕ) : Bool :=
  forceList (basis m k) fun ws =>
    ws.length == k && basisOK m k 0 ws && allXor (leafOK m k d) ws 0

theorem countP_range_eq_card (p : ℕ → Bool) (m : ℕ) :
    (List.range m).countP p = ((Finset.range m).filter fun i => p i = true).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p m = true
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [ite_eq_right h]
      simp [h]

/-- The enumeration bounds every periodic solution of the recurrence, written as a sequence
`y : ℕ → Bool`. -/
theorem seq_bound (m k d : ℕ) (hk : 2 ≤ k) (hcheck : factorCheck m k d = true)
    (y : ℕ → Bool) (hrec : ∀ n, y (n + k) = (y n ^^ y (n + 1)))
    (hper : ∀ n, y (n + m) = y n) (hne : ∃ n, n < m ∧ y n = true) :
    d ≤ (List.range m).countP y := by
  rw [factorCheck, forceList_eq, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨hlen, hb⟩, hall⟩ := hcheck
  -- the word of `y` on `m + k` bits
  have hWt : ∀ i, i < m + k → (Nat.ofBits fun i : Fin (m + k) => y i).testBit i = y i :=
    fun i hi => Nat.testBit_ofBits_lt _ i hi
  have hWlt : (Nat.ofBits fun i : Fin (m + k) => y i) < 2 ^ (m + k) := Nat.ofBits_lt_two_pow _
  generalize (Nat.ofBits fun i : Fin (m + k) => y i) = W at hWt hWlt
  have hWrec : IsRec k m W := by
    intro i hi
    rw [hWt (i + k) (by omega), hWt i (by omega), hWt (i + 1) (by omega), hrec]
  -- it is the sum of the basis words selected by its first `k` bits
  obtain ⟨r1, r2, r3⟩ := xorSel_props k m y (basis m k) 0 0 hb (isRec_zero k m)
    (Nat.two_pow_pos _)
  have hEq : W = xorSel y 0 (basis m k) 0 := by
    apply eq_of_isRec hk hWrec r1 hWlt r2
    intro i hi
    rw [hWt i (by omega), r3 i hi, hlen]
    simp [hi]
  have hleaf := allXor_xorSel (leafOK m k d) y (basis m k) 0 0 hall
  rw [← hEq] at hleaf
  simp only [leafOK, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hleaf
  have hW0 : W ≠ 0 := by
    obtain ⟨n, hn, hyn⟩ := hne
    intro h0
    have h1 := hWt n (by omega)
    rw [h0, Nat.zero_testBit, hyn] at h1
    exact Bool.false_ne_true h1
  have hWper : W >>> m = W % 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : i < k
    · rw [hWt (m + i) (by omega), hWt i (by omega), Nat.add_comm, hper]
      simp [hi]
    · have hp : 2 ^ (m + k) ≤ 2 ^ (m + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hWlt hp)]
      simp [hi]
  have hpop : popcount m W = (List.range m).countP y := by
    unfold popcount
    apply List.countP_congr
    intro i hi
    rw [hWt i (by have := List.mem_range.1 hi; omega)]
  rcases hleaf with (h | h) | h
  · exact absurd h hW0
  · exact absurd hWper h
  · rw [← hpop]
    exact h

theorem zmod2_decide_add (a b : ZMod 2) :
    decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
  revert a b; decide

theorem zmod2_eq_add_of_sum {a b c : ZMod 2} (h : a + (b + c) = 0) : c = a + b := by
  revert a b c; decide

/-- The weight of a word on `ZMod m`, counted along `0 … m-1`. -/
theorem wt_eq_countP (m : ℕ) [NeZero m] (x : ZMod m → ZMod 2) :
    wt x = (List.range m).countP fun n : ℕ => decide (x (n : ZMod m) = 1) := by
  rw [countP_range_eq_card]
  unfold wt
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt i, ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact decide_eq_true (zmod2_ne_zero.1 (mem_supp.1 hi))
  · intro a _ b _ h
    exact ZMod.val_injective m h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨(n : ZMod m), ?_, ZMod.val_cast_of_lt hn.1⟩
    rw [mem_supp, of_decide_eq_true hn.2]
    exact one_ne_zero

/-- **Minimum weight of the kernel of the circulant `{0, 1, k}` on `ZMod m`**, from the
enumeration `factorCheck m k d`: a kernel word satisfies `x (i + k) = x i + x (i + 1)`. -/
theorem trinomial_min_weight (m k d : ℕ) [NeZero m] (hk : 2 ≤ k)
    (hcheck : factorCheck m k d = true) (x : ZMod m → ZMod 2) (hx0 : x ≠ 0)
    (hx : ∀ i : ZMod m, x (i + (k : ZMod m)) = x i + x (i + 1)) : d ≤ wt x := by
  rw [wt_eq_countP]
  apply seq_bound m k d hk hcheck
  · intro n
    show decide (x ((n + k : ℕ) : ZMod m) = 1)
      = (decide (x (n : ZMod m) = 1) ^^ decide (x ((n + 1 : ℕ) : ZMod m) = 1))
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, hx]
    exact zmod2_decide_add _ _
  · intro n
    show decide (x ((n + m : ℕ) : ZMod m) = 1) = decide (x (n : ZMod m) = 1)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      apply hx0
      funext i
      by_contra hi
      exact hcon ⟨i, hi⟩
    refine ⟨i.val, ZMod.val_lt i, ?_⟩
    show decide (x ((i.val : ℕ) : ZMod m) = 1) = true
    rw [ZMod.natCast_zmod_val]
    exact decide_eq_true (zmod2_ne_zero.1 hi)

end Factor

/-! ## 2. Reading an input file -/

/-- The part of an input file that defines the code. -/
structure CodeFile where
  n : ℕ
  hx : List (List ℕ)
  hz : List (List ℕ)

/-- Parse the text of an input file `{"schema", "name", "n", "hx", "hz", "meta"}` with Lean's
JSON parser and read the fields `n`, `hx`, `hz`. -/
def parseCode (s : String) : Except String CodeFile := do
  let j ← Lean.Json.parse s
  let n ← j.getObjValAs? ℕ "n"
  let hx ← j.getObjValAs? (List (List ℕ)) "hx"
  let hz ← j.getObjValAs? (List (List ℕ)) "hz"
  pure ⟨n, hx, hz⟩

/-- The parsed file; the empty code if the text is not of the expected form. -/
def loadCode (s : String) : CodeFile :=
  match parseCode s with
  | .ok f => f
  | .error _ => ⟨0, [], []⟩

/-- The set of qubits `q ∈ {0, …, N-1}` whose number occurs in the list `l`. -/
def rowSet (N : ℕ) (l : List ℕ) : Finset (Fin N) := Finset.univ.filter fun q => q.val ∈ l

theorem mem_rowSet {N : ℕ} {l : List ℕ} {q : Fin N} : q ∈ rowSet N l ↔ q.val ∈ l := by
  unfold rowSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ q, h⟩⟩

/-- Two lists contain the same numbers. -/
def sameSet (a b : List ℕ) : Bool :=
  (a.all fun q => b.contains q) && (b.all fun q => a.contains q)

theorem rowSet_congr {N : ℕ} {a b : List ℕ} (h : sameSet a b = true) :
    rowSet N a = rowSet N b := by
  rw [sameSet, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  ext q
  rw [mem_rowSet, mem_rowSet]
  exact ⟨fun hq => List.contains_iff_mem.1 (h.1 _ hq), fun hq => List.contains_iff_mem.1 (h.2 _ hq)⟩

/-- Row number `t + s` of the model is, as a set, the `s`-th row of the list, for every `s`. -/
def rowsMatch (model : ℕ → List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | t, r :: rs => sameSet r (model t) && rowsMatch model (t + 1) rs

theorem rowsMatch_getElem (model : ℕ → List ℕ) :
    ∀ (rs : List (List ℕ)) (t : ℕ), rowsMatch model t rs = true →
      ∀ (s : ℕ) (hs : s < rs.length), sameSet rs[s] (model (t + s)) = true := by
  intro rs
  induction rs with
  | nil =>
    intro t _ s hs
    exact absurd hs (Nat.not_lt_zero s)
  | cons r rs ih =>
    intro t h s hs
    rw [rowsMatch, Bool.and_eq_true] at h
    cases s with
    | zero => exact h.1
    | succ s =>
      have h1 := ih (t + 1) h.2 s (Nat.lt_of_succ_lt_succ hs)
      rw [show t + 1 + s = t + (s + 1) by omega] at h1
      exact h1

/-! ## 3. The model rows as lists of qubit numbers -/

/-- `chk(i,j)` in the program's numbering `q = b·m² + m·i + j`:
`{m·(i+a) + j : a ∈ F} ∪ {m² + m·i + (j−a) : a ∈ G}`, indices modulo `m`. -/
def chkList (m : ℕ) (F G : List (ZMod m)) (i j : ZMod m) : List ℕ :=
  F.map (fun a => m * (i + a).val + j.val) ++ G.map (fun a => m * m + (m * i.val + (j - a).val))

/-- `bnd(i,j)` in the program's numbering:
`{m·i + (j+a) : a ∈ G} ∪ {m² + m·(i−a) + j : a ∈ F}`, indices modulo `m`. -/
def bndList (m : ℕ) (F G : List (ZMod m)) (i j : ZMod m) : List ℕ :=
  G.map (fun a => m * i.val + (j + a).val) ++ F.map (fun a => m * m + (m * (i - a).val + j.val))

theorem map_enc_chk (m : ℕ) [NeZero m] (F G : List (ZMod m)) (i j : ZMod m) :
    (chkRow F.toFinset G.toFinset (i, j)).map (enc m).toEmbedding
      = rowSet (2 * (m * m)) (chkList m F G i j) := by
  ext q
  rw [Finset.mem_map, mem_rowSet]
  constructor
  · rintro ⟨s, hs, rfl⟩
    show qnum m s ∈ chkList m F G i j
    rcases Finset.mem_disjSum.1 hs with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_toFinset.1 ha, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_toFinset.1 ha, rfl⟩)
  · intro hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      refine ⟨Sum.inl (i + a, j), ?_, Fin.ext he⟩
      exact Finset.mem_disjSum.2
        (Or.inl ⟨_, Finset.mem_image.2 ⟨a, List.mem_toFinset.2 ha, rfl⟩, rfl⟩)
    · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      refine ⟨Sum.inr (i, j - a), ?_, Fin.ext he⟩
      exact Finset.mem_disjSum.2
        (Or.inr ⟨_, Finset.mem_image.2 ⟨a, List.mem_toFinset.2 ha, rfl⟩, rfl⟩)

theorem map_enc_bnd (m : ℕ) [NeZero m] (F G : List (ZMod m)) (i j : ZMod m) :
    (bndRow F.toFinset G.toFinset (i, j)).map (enc m).toEmbedding
      = rowSet (2 * (m * m)) (bndList m F G i j) := by
  ext q
  rw [Finset.mem_map, mem_rowSet]
  constructor
  · rintro ⟨s, hs, rfl⟩
    show qnum m s ∈ bndList m F G i j
    rcases Finset.mem_disjSum.1 hs with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact List.mem_append_left _ (List.mem_map.2 ⟨a, List.mem_toFinset.1 ha, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_toFinset.1 ha, rfl⟩)
  · intro hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      refine ⟨Sum.inl (i, j + a), ?_, Fin.ext he⟩
      exact Finset.mem_disjSum.2
        (Or.inl ⟨_, Finset.mem_image.2 ⟨a, List.mem_toFinset.2 ha, rfl⟩, rfl⟩)
    · obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      refine ⟨Sum.inr (i - a, j), ?_, Fin.ext he⟩
      exact Finset.mem_disjSum.2
        (Or.inr ⟨_, Finset.mem_image.2 ⟨a, List.mem_toFinset.2 ha, rfl⟩, rfl⟩)

/-! ## 4. From "row `m·i + j` of the file is model row `(i, j)`" to `IsProductModel` -/

/-- If row number `t` of `rows` is, as a set, the model row `(t / m, t % m)` for all
`t < m²`, then the rows of the list and the rows of the model are the same set of rows. -/
theorem range_rows_eq (m : ℕ) [NeZero m] (rows : List (List ℕ)) (hlen : rows.length = m * m)
    (model : ZMod m × ZMod m → Finset (Qubit (ZMod m))) (modelList : ZMod m → ZMod m → List ℕ)
    (hmodel : ∀ i j,
      (model (i, j)).map (enc m).toEmbedding = rowSet (2 * (m * m)) (modelList i j))
    (hmatch : rowsMatch (fun t => modelList ((t / m : ℕ) : ZMod m) ((t % m : ℕ) : ZMod m)) 0 rows
      = true) :
    Set.range (fun t : Fin rows.length => rowSet (2 * (m * m)) (rows.get t)) =
      Set.range (fun p : ZMod m × ZMod m => (model p).map (enc m).toEmbedding) := by
  have key : ∀ (t : ℕ) (ht : t < rows.length), rowSet (2 * (m * m)) rows[t]
      = (model (((t / m : ℕ) : ZMod m), ((t % m : ℕ) : ZMod m))).map (enc m).toEmbedding := by
    intro t ht
    rw [hmodel]
    have h1 := rowsMatch_getElem _ rows 0 hmatch t ht
    rw [Nat.zero_add] at h1
    exact rowSet_congr h1
  ext S
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (key t.val t.isLt).symm⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hlt : m * i.val + j.val < rows.length := by
      rw [hlen]
      exact lt_sq m i j
    refine ⟨⟨m * i.val + j.val, hlt⟩, ?_⟩
    show rowSet (2 * (m * m)) rows[m * i.val + j.val] = _
    rw [key _ hlt]
    have h1 : (m * i.val + j.val) / m = i.val := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (ZMod.val_lt j), add_zero]
    have h2 : (m * i.val + j.val) % m = j.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt j)]
    rw [h1, h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `IsProductModel` depends only on the sets of rows. -/
theorem isProductModel_of_range_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {N : Type*} [Fintype N] [DecidableEq N] {ι κ ι' κ' : Type*} {e : Qubit G ≃ N}
    {f g : Finset G} {checks : ι → Finset N} {stabs : κ → Finset N} {checks' : ι' → Finset N}
    {stabs' : κ' → Finset N} (h : IsProductModel e f g checks stabs)
    (hc : Set.range checks' = Set.range checks) (hs : Set.range stabs' = Set.range stabs) :
    IsProductModel e f g checks' stabs' where
  checks_eq := hc.trans h.checks_eq
  stabs_sub := by
    rw [hs]
    exact h.stabs_sub
  stabs_span := fun p => by
    rw [rowSpace_eq_of_range_eq hs]
    exact h.stabs_span p

theorem range_map_eq {α β ι κ : Type*} (φ : α → β) {H : ι → α} {H' : κ → α}
    (h : Set.range H = Set.range H') :
    Set.range (fun i => φ (H i)) = Set.range (fun k => φ (H' k)) := by
  have h1 : (fun i => φ (H i)) = φ ∘ H := rfl
  have h2 : (fun k => φ (H' k)) = φ ∘ H' := rfl
  rw [h1, h2, Set.range_comp, Set.range_comp, h]

/-- **The test on the file** (a finite computation): there are `m²` rows in `hx` and in
`hz`; row number `m·i + j` of `hx` is, as a set, `chk(i,j)` and row number `m·i + j` of `hz`
is `bnd(i,j)`, for the shift set `F` in both factors, in the numbering `q = b·m² + m·i + j`. -/
def fileCheck (m : ℕ) (F : List (ZMod m)) (f : CodeFile) : Bool :=
  f.hx.length == m * m && f.hz.length == m * m &&
    rowsMatch (fun t => chkList m F F ((t / m : ℕ) : ZMod m) ((t % m : ℕ) : ZMod m)) 0 f.hx &&
    rowsMatch (fun t => bndList m F F ((t / m : ℕ) : ZMod m) ((t % m : ℕ) : ZMod m)) 0 f.hz

/-- A file that passes `fileCheck` satisfies the sector-Z hypotheses of `Code03.lean`. -/
theorem modelZ_of_fileCheck (m : ℕ) [NeZero m] (F : List (ZMod m)) (f : CodeFile)
    (h : fileCheck m F f = true) :
    IsProductModel (enc m) F.toFinset F.toFinset
      (fun t : Fin f.hx.length => rowSet (2 * (m * m)) (f.hx.get t))
      (fun t : Fin f.hz.length => rowSet (2 * (m * m)) (f.hz.get t)) := by
  rw [fileCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hlx, hlz⟩, hmx⟩, hmz⟩ := h
  exact isProductModel_of_range_eq (numbered_model_Z m F.toFinset F.toFinset)
    (range_rows_eq m f.hx hlx (chkRow F.toFinset F.toFinset) (chkList m F F)
      (map_enc_chk m F F) hmx)
    (range_rows_eq m f.hz hlz (bndRow F.toFinset F.toFinset) (bndList m F F)
      (map_enc_bnd m F F) hmz)

/-- … and the sector-X hypotheses (rows sent through the program's `transpose`). -/
theorem modelX_of_fileCheck (m : ℕ) [NeZero m] (F : List (ZMod m)) (f : CodeFile)
    (h : fileCheck m F f = true) :
    IsProductModel (enc m) F.toFinset F.toFinset
      (fun t : Fin f.hz.length =>
        (rowSet (2 * (m * m)) (f.hz.get t)).map (tauN m).toEmbedding)
      (fun t : Fin f.hx.length =>
        (rowSet (2 * (m * m)) (f.hx.get t)).map (tauN m).toEmbedding) := by
  rw [fileCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hlx, hlz⟩, hmx⟩, hmz⟩ := h
  exact isProductModel_of_range_eq (numbered_model_X m F.toFinset F.toFinset)
    (range_map_eq (fun s => s.map (tauN m).toEmbedding)
      (range_rows_eq m f.hz hlz (bndRow F.toFinset F.toFinset) (bndList m F F)
        (map_enc_bnd m F F) hmz))
    (range_map_eq (fun s => s.map (tauN m).toEmbedding)
      (range_rows_eq m f.hx hlx (chkRow F.toFinset F.toFinset) (chkList m F F)
        (map_enc_chk m F F) hmx))

/-! ## 5. Checking a given support against a dual certificate -/

/-- The list has no repeated entry and all entries are below `N`. -/
def listOK (N : ℕ) (l : List ℕ) : Bool := decide l.Nodup && l.all fun q => decide (q < N)

theorem card_rowSet {N : ℕ} {l : List ℕ} (h : listOK N l = true) :
    (rowSet N l).card = l.length := by
  rw [listOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h2 : ∀ q ∈ l, q < N := fun q hq => of_decide_eq_true (h.2 q hq)
  have hmap : (rowSet N l).map Fin.valEmbedding = l.toFinset := by
    ext n
    rw [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_rowSet.1 hq
    · intro hn
      exact ⟨⟨n, h2 n hn⟩, mem_rowSet.2 hn, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup h.1]

theorem listOK_filter {N : ℕ} {l : List ℕ} (p : ℕ → Bool) (h : listOK N l = true) :
    listOK N (l.filter p) = true := by
  rw [listOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  exact ⟨h.1.filter p, fun q hq => h.2 q (List.mem_filter.1 hq).1⟩

theorem rowSet_inter {N : ℕ} (a b : List ℕ) :
    rowSet N a ∩ rowSet N b = rowSet N (a.filter fun q => b.contains q) := by
  ext q
  rw [Finset.mem_inter, mem_rowSet, mem_rowSet, mem_rowSet]
  constructor
  · intro h
    exact List.mem_filter.2 ⟨h.1, List.contains_iff_mem.2 h.2⟩
  · intro h
    have h' := List.mem_filter.1 h
    exact ⟨h'.1, List.contains_iff_mem.1 h'.2⟩

/-- The overlap parity of two rows, computed on the lists. -/
theorem parityOn_rowSet {N : ℕ} {a b : List ℕ} (ha : listOK N a = true) :
    parityOn (rowSet N a) (indicator (rowSet N b))
      = ((a.countP fun q => b.contains q : ℕ) : ZMod 2) := by
  rw [parityOn_indicator, rowSet_inter, card_rowSet (listOK_filter _ ha),
    List.countP_eq_length_filter]

/-- A set `W` with even overlap with every X-check is a nontrivial Z-type logical as soon as
some set `U` has even overlap with every Z-check and odd overlap with `W`. -/
theorem isLogical_of_dual {Q ι κ : Type*} [Fintype Q] [DecidableEq Q] (hx : ι → Finset Q)
    (hz : κ → Finset Q) (comm : ∀ i k, parityOn (hx i) (indicator (hz k)) = 0) (W U : Finset Q)
    (h1 : ∀ i, parityOn (hx i) (indicator W) = 0)
    (h2 : ∀ k, parityOn (hz k) (indicator U) = 0)
    (h3 : parityOn U (indicator W) = 1) :
    (Sector.ofChecks hx hz comm).IsLogical (indicator W) := by
  refine ⟨h1, fun hW => ?_⟩
  have hle : rowSpace hz ≤ kerOf (fun _ : Unit => U) := by
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩ _
    show parityOn U (indicator (hz k)) = 0
    rw [parityOn_indicator_comm]
    exact h2 k
  have h0 : parityOn U (indicator W) = 0 := hle hW ()
  rw [h3] at h0
  exact one_ne_zero h0

/-- **The test of a witness** (a finite computation): `W` and `U` are lists of distinct
qubit numbers below `N`, and so is every row of the file; `W` has `d` entries; `W` meets
every row of `hx` in an even number of qubits; `U` meets every row of `hz` in an even number
of qubits and `W` in an odd number. -/
def witnessCheck (N d : ℕ) (f : CodeFile) (W U : List ℕ) : Bool :=
  listOK N W && listOK N U && W.length == d &&
    (f.hx.all fun r => listOK N r && (r.countP fun q => W.contains q) % 2 == 0) &&
    (f.hz.all fun r => listOK N r && (r.countP fun q => U.contains q) % 2 == 0) &&
    (U.countP fun q => W.contains q) % 2 == 1

theorem witness_isLogical (N d : ℕ) (f : CodeFile) (W U : List ℕ)
    (h : witnessCheck N d f W U = true)
    (comm : ∀ (i : Fin f.hx.length) (k : Fin f.hz.length),
      parityOn (rowSet N (f.hx.get i)) (indicator (rowSet N (f.hz.get k))) = 0) :
    (Sector.ofChecks (fun t : Fin f.hx.length => rowSet N (f.hx.get t))
        (fun t : Fin f.hz.length => rowSet N (f.hz.get t)) comm).IsLogical
        (indicator (rowSet N W)) ∧
      wt (indicator (rowSet N W)) = d := by
  simp only [witnessCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hW, hU⟩, hlen⟩, hxs⟩, hzs⟩, hUW⟩ := h
  refine ⟨isLogical_of_dual _ _ comm (rowSet N W) (rowSet N U) (fun i => ?_) (fun k => ?_) ?_, ?_⟩
  · have h1 := hxs _ (List.get_mem f.hx i)
    rw [parityOn_rowSet h1.1]
    exact ZMod.natCast_eq_zero_iff_even.2 (Nat.even_iff.2 h1.2)
  · have h1 := hzs _ (List.get_mem f.hz k)
    rw [parityOn_rowSet h1.1]
    exact ZMod.natCast_eq_zero_iff_even.2 (Nat.even_iff.2 h1.2)
  · rw [parityOn_rowSet hU]
    exact ZMod.natCast_eq_one_iff_odd.2 (Nat.odd_iff.2 hUW)
  · rw [wt_indicator, card_rowSet hW, hlen]

/-- The part of an answer file that is checked. -/
structure Answer where
  sector : String
  support : List ℕ

/-- Read `"witness_sector"` and `"witness_support"` from the text of an answer file. -/
def parseAnswer (s : String) : Except String Answer := do
  let j ← Lean.Json.parse s
  let sector ← j.getObjValAs? String "witness_sector"
  let support ← j.getObjValAs? (List ℕ) "witness_support"
  pure ⟨sector, support⟩

/-- The parsed answer; empty if the text is not of the expected form. -/
def loadAnswer (s : String) : Answer :=
  match parseAnswer s with
  | .ok a => a
  | .error _ => ⟨"", []⟩

/-! ## 6. code3: `data/code3.json`, m = 63, shifts {0, 1, 6}, d = 32 -/

/-! ### The factor code -/

theorem sum_F3 (φ : ZMod 63 → ZMod 2) : ∑ a ∈ F3, φ a = φ 0 + (φ 1 + φ 6) := by
  have h1 : (0 : ZMod 63) ∉ ({1, 6} : Finset (ZMod 63)) := by decide
  have h2 : (1 : ZMod 63) ∉ ({6} : Finset (ZMod 63)) := by decide
  unfold F3
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]

/-- The enumeration for m = 63, k = 6: 64 candidate words.  Evaluated by the kernel. -/
theorem factorCheck63 : factorCheck 63 6 32 = true := by decide +kernel

/-- **Every nonzero word of the kernel of the circulant {0,1,6} on ZMod 63 has weight ≥ 32.** -/
theorem factor63_min_weight :
    ∀ x : ZMod 63 → ZMod 2, x ≠ 0 → circ F3 *ᵥ x = 0 → 32 ≤ wt x := by
  intro x hx0 hx
  refine trinomial_min_weight 63 6 32 (by norm_num) factorCheck63 x hx0 (fun i => ?_)
  have h := congrFun hx i
  rw [circ_mulVec_apply, sum_F3, add_zero] at h
  rw [Nat.cast_ofNat]
  exact zmod2_eq_add_of_sum h

/-- The support of a kernel word of weight 32 (the 32 rows `q / 63` occupied by the agent's
witness for code3). -/
def supp63 : List ℕ :=
  [0, 6, 11, 12, 16, 18, 21, 22, 23, 24, 26, 30, 31, 32, 35, 38, 40, 41, 43, 44, 45, 47, 48, 51,
    52, 54, 56, 58, 59, 60, 61, 62]

/-- The word with support `supp63`. -/
def word63 : ZMod 63 → ZMod 2 := fun i => if i.val ∈ supp63 then 1 else 0

/-- **A kernel word of weight exactly 32 exists.** -/
theorem factor63_attained :
    ∃ a : ZMod 63 → ZMod 2, a ≠ 0 ∧ circ F3 *ᵥ a = 0 ∧ wt a = 32 := by
  refine ⟨word63, ?_, ?_, ?_⟩
  · intro h
    have h0 : word63 0 = 0 := congrFun h 0
    revert h0
    decide +kernel
  · funext i
    rw [circ_mulVec_apply, sum_F3]
    revert i
    decide +kernel
  · rw [wt_eq_countP]
    decide +kernel

/-! ### The file -/

/-- The text of `data/code3.json`. -/
def code3Json : String := include_str "../data/code3.json"

/-- What Lean's JSON parser reads from it. -/
@[irreducible] def file3 : CodeFile := loadCode code3Json

/-- **The X-checks of code3**: one for each row of `"hx"`; `hx3 t` is the set of qubits
listed in row `t`. -/
def hx3 : Fin file3.hx.length → Finset (Fin 7938) := fun t => rowSet 7938 (file3.hx.get t)

/-- **The Z-checks of code3**: one for each row of `"hz"`. -/
def hz3 : Fin file3.hz.length → Finset (Fin 7938) := fun t => rowSet 7938 (file3.hz.get t)

/-- The embedded text has 295058 bytes; the file declares 7938 qubits and has 3969 rows in
`"hx"` and in `"hz"`; no row repeats a qubit and every entry is below 7938.
(`native_decide`) -/
theorem code3_file : code3Json.utf8ByteSize = 295058 ∧ file3.n = 7938 ∧
    file3.hx.length = 3969 ∧ file3.hz.length = 3969 ∧
    ∀ r ∈ file3.hx ++ file3.hz, r.Nodup ∧ ∀ q ∈ r, q < 7938 := by
  native_decide

/-- **The file is the product model** (`native_decide`): row `63·i + j` of `"hx"` is
`chk(i,j)` and row `63·i + j` of `"hz"` is `bnd(i,j)`, for all `i, j < 63`, with shifts
`{0, 1, 6}` and qubit numbers `b·63² + 63·i + j`. -/
theorem file3_check : fileCheck 63 [0, 1, 6] file3 = true := by native_decide

theorem F3_eq : ([0, 1, 6] : List (ZMod 63)).toFinset = F3 := by decide

/-- Sector Z of the file satisfies the hypotheses of `Code03.code3_distance`. -/
theorem code3_modelZ : IsProductModel (enc 63) F3 F3 hx3 hz3 := by
  have h := modelZ_of_fileCheck 63 [0, 1, 6] file3 file3_check
  rw [F3_eq] at h
  exact h

/-- Sector X of the file satisfies them too. -/
theorem code3_modelX : IsProductModel (enc 63) F3 F3
    (fun k => (hz3 k).map (tauN 63).toEmbedding) (fun k => (hx3 k).map (tauN 63).toEmbedding) := by
  have h := modelX_of_fileCheck 63 [0, 1, 6] file3 file3_check
  rw [F3_eq] at h
  exact h

/-- The X-checks and the Z-checks of code3 commute. -/
theorem comm3 : ∀ i k, parityOn (hx3 i) (indicator (hz3 k)) = 0 := code3_modelZ.comm

/-- The same, read in the other order. -/
theorem comm3' : ∀ k i, parityOn (hz3 k) (indicator (hx3 i)) = 0 := fun k i => by
  rw [parityOn_indicator_comm]
  exact comm3 i k

/-! ### The distance -/

theorem code3_all :
    (∀ v, v ∈ kerOf hx3 → v ∉ rowSpace hz3 → 32 ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz3 → v ∉ rowSpace hx3 → 32 ≤ wt v) ∧
      (∃ v, v ∈ kerOf hx3 ∧ v ∉ rowSpace hz3 ∧ wt v = 32) ∧
      (∃ v, v ∈ kerOf hz3 ∧ v ∉ rowSpace hx3 ∧ wt v = 32) :=
  code3_distance hx3 hz3 code3_modelZ code3_modelX factor63_min_weight factor63_attained

/-- **code3, d_Z ≥ 32.**  Every nontrivial Z-type logical operator of the code in
`data/code3.json` has weight at least 32. -/
theorem code3_dZ_ge : ∀ v, (Sector.ofChecks hx3 hz3 comm3).IsLogical v → 32 ≤ wt v :=
  fun v hv => code3_all.1 v hv.1 hv.2

/-- **code3, d_X ≥ 32.**  Every nontrivial X-type logical operator has weight at least 32. -/
theorem code3_dX_ge : ∀ v, (Sector.ofChecks hz3 hx3 comm3').IsLogical v → 32 ≤ wt v :=
  fun v hv => code3_all.2.1 v hv.1 hv.2

/-- **code3: a Z-type logical operator of weight 32 exists.** -/
theorem code3_attained : ∃ v, (Sector.ofChecks hx3 hz3 comm3).IsLogical v ∧ wt v = 32 := by
  obtain ⟨v, h1, h2, h3⟩ := code3_all.2.2.1
  exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- **code3: an X-type logical operator of weight 32 exists.** -/
theorem code3_attained_X : ∃ v, (Sector.ofChecks hz3 hx3 comm3').IsLogical v ∧ wt v = 32 := by
  obtain ⟨v, h1, h2, h3⟩ := code3_all.2.2.2
  exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- **code3: d_Z = 32** — a Z-type logical of least weight has weight 32. -/
theorem code3_dZ_eq : ∃ v, (Sector.ofChecks hx3 hz3 comm3).IsMinLogical v ∧ wt v = 32 := by
  obtain ⟨v, hv, hw⟩ := code3_attained
  exact ⟨v, ⟨hv, fun w hw' => by rw [hw]; exact code3_dZ_ge w hw'⟩, hw⟩

/-- **code3: d_X = 32.** -/
theorem code3_dX_eq : ∃ v, (Sector.ofChecks hz3 hx3 comm3').IsMinLogical v ∧ wt v = 32 := by
  obtain ⟨v, hv, hw⟩ := code3_attained_X
  exact ⟨v, ⟨hv, fun w hw' => by rw [hw]; exact code3_dX_ge w hw'⟩, hw⟩

/-! ### The agent's witness -/

/-- The text of `data/code3_answer.json`. -/
def answer3Json : String := include_str "../data/code3_answer.json"

/-- Its `"witness_sector"` and `"witness_support"`. -/
@[irreducible] def answer3 : Answer := loadAnswer answer3Json

/-- The test of the witness (`native_decide`), with the dual certificate `supp63`: the
qubits `(0, 0, j)`, `j ∈ supp63`. -/
theorem witness3_check :
    (answer3.sector == "Z" && witnessCheck 7938 32 file3 answer3.support supp63) = true := by
  native_decide

/-- **The support in `data/code3_answer.json` is a Z-type logical operator of code3 of
weight 32** (its sector is recorded as `"Z"`). -/
theorem code3_witness : answer3.sector = "Z" ∧
    (Sector.ofChecks hx3 hz3 comm3).IsLogical (indicator (rowSet 7938 answer3.support)) ∧
    wt (indicator (rowSet 7938 answer3.support)) = 32 := by
  have h := witness3_check
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, witness_isLogical 7938 32 file3 answer3.support supp63 h.2 comm3⟩

/-! ## 7. code5: `data/code5.json`, m = 85, shifts {0, 1, 16}, d = 40 -/

/-! ### The factor code -/

theorem sum_F5 (φ : ZMod 85 → ZMod 2) : ∑ a ∈ F5, φ a = φ 0 + (φ 1 + φ 16) := by
  have h1 : (0 : ZMod 85) ∉ ({1, 16} : Finset (ZMod 85)) := by decide
  have h2 : (1 : ZMod 85) ∉ ({16} : Finset (ZMod 85)) := by decide
  unfold F5
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]

/-- The enumeration for m = 85, k = 16: 65536 candidate words.  Evaluated by the kernel. -/
theorem factorCheck85 : factorCheck 85 16 40 = true := by decide +kernel

/-- **Every nonzero word of the kernel of the circulant {0,1,16} on ZMod 85 has weight ≥ 40.** -/
theorem factor85_min_weight :
    ∀ x : ZMod 85 → ZMod 2, x ≠ 0 → circ F5 *ᵥ x = 0 → 40 ≤ wt x := by
  intro x hx0 hx
  refine trinomial_min_weight 85 16 40 (by norm_num) factorCheck85 x hx0 (fun i => ?_)
  have h := congrFun hx i
  rw [circ_mulVec_apply, sum_F5, add_zero] at h
  rw [Nat.cast_ofNat]
  exact zmod2_eq_add_of_sum h

/-- The support of a kernel word of weight 40 (the 40 rows `q / 85` occupied by the agent's
witness for code5). -/
def supp85 : List ℕ :=
  [0, 8, 10, 11, 13, 16, 23, 24, 25, 27, 28, 29, 31, 32, 38, 41, 42, 45, 46, 48, 53, 54, 56, 58,
    60, 62, 63, 64, 68, 70, 71, 72, 73, 74, 75, 76, 77, 80, 83, 84]

/-- The word with support `supp85`. -/
def word85 : ZMod 85 → ZMod 2 := fun i => if i.val ∈ supp85 then 1 else 0

/-- **A kernel word of weight exactly 40 exists.** -/
theorem factor85_attained :
    ∃ a : ZMod 85 → ZMod 2, a ≠ 0 ∧ circ F5 *ᵥ a = 0 ∧ wt a = 40 := by
  refine ⟨word85, ?_, ?_, ?_⟩
  · intro h
    have h0 : word85 0 = 0 := congrFun h 0
    revert h0
    decide +kernel
  · funext i
    rw [circ_mulVec_apply, sum_F5]
    revert i
    decide +kernel
  · rw [wt_eq_countP]
    decide +kernel

/-! ### The file -/

/-- The text of `data/code5.json`. -/
def code5Json : String := include_str "../data/code5.json"

/-- What Lean's JSON parser reads from it. -/
@[irreducible] def file5 : CodeFile := loadCode code5Json

/-- **The X-checks of code5**: one for each row of `"hx"`. -/
def hx5 : Fin file5.hx.length → Finset (Fin 14450) := fun t => rowSet 14450 (file5.hx.get t)

/-- **The Z-checks of code5**: one for each row of `"hz"`. -/
def hz5 : Fin file5.hz.length → Finset (Fin 14450) := fun t => rowSet 14450 (file5.hz.get t)

/-- The embedded text has 569215 bytes; the file declares 14450 qubits and has 7225 rows in
`"hx"` and in `"hz"`; no row repeats a qubit and every entry is below 14450.
(`native_decide`) -/
theorem code5_file : code5Json.utf8ByteSize = 569215 ∧ file5.n = 14450 ∧
    file5.hx.length = 7225 ∧ file5.hz.length = 7225 ∧
    ∀ r ∈ file5.hx ++ file5.hz, r.Nodup ∧ ∀ q ∈ r, q < 14450 := by
  native_decide

/-- **The file is the product model** (`native_decide`): row `85·i + j` of `"hx"` is
`chk(i,j)` and row `85·i + j` of `"hz"` is `bnd(i,j)`, for all `i, j < 85`, with shifts
`{0, 1, 16}` and qubit numbers `b·85² + 85·i + j`. -/
theorem file5_check : fileCheck 85 [0, 1, 16] file5 = true := by native_decide

theorem F5_eq : ([0, 1, 16] : List (ZMod 85)).toFinset = F5 := by decide

/-- Sector Z of the file satisfies the hypotheses of `Code03.code5_distance`. -/
theorem code5_modelZ : IsProductModel (enc 85) F5 F5 hx5 hz5 := by
  have h := modelZ_of_fileCheck 85 [0, 1, 16] file5 file5_check
  rw [F5_eq] at h
  exact h

/-- Sector X of the file satisfies them too. -/
theorem code5_modelX : IsProductModel (enc 85) F5 F5
    (fun k => (hz5 k).map (tauN 85).toEmbedding) (fun k => (hx5 k).map (tauN 85).toEmbedding) := by
  have h := modelX_of_fileCheck 85 [0, 1, 16] file5 file5_check
  rw [F5_eq] at h
  exact h

/-- The X-checks and the Z-checks of code5 commute. -/
theorem comm5 : ∀ i k, parityOn (hx5 i) (indicator (hz5 k)) = 0 := code5_modelZ.comm

/-- The same, read in the other order. -/
theorem comm5' : ∀ k i, parityOn (hz5 k) (indicator (hx5 i)) = 0 := fun k i => by
  rw [parityOn_indicator_comm]
  exact comm5 i k

/-! ### The distance -/

theorem code5_all :
    (∀ v, v ∈ kerOf hx5 → v ∉ rowSpace hz5 → 40 ≤ wt v) ∧
      (∀ v, v ∈ kerOf hz5 → v ∉ rowSpace hx5 → 40 ≤ wt v) ∧
      (∃ v, v ∈ kerOf hx5 ∧ v ∉ rowSpace hz5 ∧ wt v = 40) ∧
      (∃ v, v ∈ kerOf hz5 ∧ v ∉ rowSpace hx5 ∧ wt v = 40) ∧
      (∀ v, v ∈ kerOf hx5 → Even (wt v)) ∧ (∀ v, v ∈ kerOf hz5 → Even (wt v)) :=
  code5_distance hx5 hz5 code5_modelZ code5_modelX factor85_min_weight factor85_attained

/-- **code5, d_Z ≥ 40.**  Every nontrivial Z-type logical operator of the code in
`data/code5.json` has weight at least 40. -/
theorem code5_dZ_ge : ∀ v, (Sector.ofChecks hx5 hz5 comm5).IsLogical v → 40 ≤ wt v :=
  fun v hv => code5_all.1 v hv.1 hv.2

/-- **code5, d_X ≥ 40.**  Every nontrivial X-type logical operator has weight at least 40. -/
theorem code5_dX_ge : ∀ v, (Sector.ofChecks hz5 hx5 comm5').IsLogical v → 40 ≤ wt v :=
  fun v hv => code5_all.2.1 v hv.1 hv.2

/-- **code5: a Z-type logical operator of weight 40 exists.** -/
theorem code5_attained : ∃ v, (Sector.ofChecks hx5 hz5 comm5).IsLogical v ∧ wt v = 40 := by
  obtain ⟨v, h1, h2, h3⟩ := code5_all.2.2.1
  exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- **code5: an X-type logical operator of weight 40 exists.** -/
theorem code5_attained_X : ∃ v, (Sector.ofChecks hz5 hx5 comm5').IsLogical v ∧ wt v = 40 := by
  obtain ⟨v, h1, h2, h3⟩ := code5_all.2.2.2.1
  exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- **code5: d_Z = 40** — a Z-type logical of least weight has weight 40. -/
theorem code5_dZ_eq : ∃ v, (Sector.ofChecks hx5 hz5 comm5).IsMinLogical v ∧ wt v = 40 := by
  obtain ⟨v, hv, hw⟩ := code5_attained
  exact ⟨v, ⟨hv, fun w hw' => by rw [hw]; exact code5_dZ_ge w hw'⟩, hw⟩

/-- **code5: d_X = 40.** -/
theorem code5_dX_eq : ∃ v, (Sector.ofChecks hz5 hx5 comm5').IsMinLogical v ∧ wt v = 40 := by
  obtain ⟨v, hv, hw⟩ := code5_attained_X
  exact ⟨v, ⟨hv, fun w hw' => by rw [hw]; exact code5_dX_ge w hw'⟩, hw⟩

/-! ### The agent's witness -/

/-- The text of `data/code5_answer.json`. -/
def answer5Json : String := include_str "../data/code5_answer.json"

/-- Its `"witness_sector"` and `"witness_support"`. -/
@[irreducible] def answer5 : Answer := loadAnswer answer5Json

/-- The test of the witness (`native_decide`), with the dual certificate `supp85`: the
qubits `(0, 0, j)`, `j ∈ supp85`. -/
theorem witness5_check :
    (answer5.sector == "Z" && witnessCheck 14450 40 file5 answer5.support supp85) = true := by
  native_decide

/-- **The support in `data/code5_answer.json` is a Z-type logical operator of code5 of
weight 40** (its sector is recorded as `"Z"`). -/
theorem code5_witness : answer5.sector = "Z" ∧
    (Sector.ofChecks hx5 hz5 comm5).IsLogical (indicator (rowSet 14450 answer5.support)) ∧
    wt (indicator (rowSet 14450 answer5.support)) = 40 := by
  have h := witness5_check
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, witness_isLogical 14450 40 file5 answer5.support supp85 h.2 comm5⟩

end QEDVerify.Cert03

/-! ## Axiom audit -/

#print axioms QEDVerify.Cert03.factor63_min_weight
#print axioms QEDVerify.Cert03.factor63_attained
#print axioms QEDVerify.Cert03.factor85_min_weight
#print axioms QEDVerify.Cert03.factor85_attained
#print axioms QEDVerify.Cert03.code3_file
#print axioms QEDVerify.Cert03.code3_dZ_ge
#print axioms QEDVerify.Cert03.code3_dX_ge
#print axioms QEDVerify.Cert03.code3_attained
#print axioms QEDVerify.Cert03.code3_attained_X
#print axioms QEDVerify.Cert03.code3_dZ_eq
#print axioms QEDVerify.Cert03.code3_dX_eq
#print axioms QEDVerify.Cert03.code3_witness
#print axioms QEDVerify.Cert03.code5_file
#print axioms QEDVerify.Cert03.code5_dZ_ge
#print axioms QEDVerify.Cert03.code5_dX_ge
#print axioms QEDVerify.Cert03.code5_attained
#print axioms QEDVerify.Cert03.code5_attained_X
#print axioms QEDVerify.Cert03.code5_dZ_eq
#print axioms QEDVerify.Cert03.code5_dX_eq
#print axioms QEDVerify.Cert03.code5_witness
