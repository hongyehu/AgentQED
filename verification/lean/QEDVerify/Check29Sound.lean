/-
Soundness of the verified checker `check29` ("patch cover": code29, code30).

## What is proved

`check29_sound`: let `f` be a parsed input file (`n`, the rows `hx`, the rows `hz`), `W` a
cutoff and `sec` a sector.  If

* `checkInput f sec = true` (the tables that the checker builds for the sector have every
  property the proof uses, and the rows of `hx` and `hz` commute), and
* `checkJob f W sec j = true` for every job `j < numJobs f W sec`,

then the sector `sec` of the CSS code of `f` has no nontrivial logical operator of weight `≤ W`:

  `∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) _).IsLogical v → W < wt v`.

For `sec = Sec.Z` the checks are the rows of `hx` and the stabilizers the rows of `hz` (Z-type
operators); for `sec = Sec.X` the roles are exchanged.  `checks f sec i` is row `i` as a set of
qubits `Fin f.n` (`rowSet`); `Sector.ofChecks`, `IsLogical`, `wt` are those of `Basic.lean`.
The proof of commutation that `Sector.ofChecks` needs is `check29_comm`, derived from
`checkInput`.  No property of the code is a hypothesis.

`checkInput`, `numJobs`, `checkJob` are the functions of `Check29Def.lean`; the executable
`check29` (`Check29Main.lean`) evaluates exactly these on the file it is given.

## The argument (rule numbers of `verification/rules/BY_CODE.md`)

Let `v` be a logical operator of weight `≤ W`.

* C29-R2 — `three_mul_occ_le` (`Check29Geom`): `v` occupies at most `W / 3` patches in each
  layer; the hypotheses are tested by `geomOK`.
* C29-R3 — `exists_block` on `covDFS_sound`: job 0 has checked that every such set of patches
  lies in a block; so there are blocks `A`, `B` with `v` inside their rectangle.  (The cover is
  the solver's; its construction is not trusted, its completeness is checked.)
* C29-R4 — `visit_sound`: the job of `A` applies `inspect` to the state reached along `B`.
* C29-R5, R6 — `stepB_fold`, `mem_rowsAB`, `foldl_add` (`Check29Span`): the row of every qubit
  of `v` was presented to the elimination, so `maskX v` (the XOR of these rows: the word, its
  label and its syndrome in one number) is a XOR of pivots and outputs; `ech_low`: since the
  syndrome of `v` is zero, only label pivots occur.  One elimination replaces the solver's two
  stages and its trie with rollback.
* C29-R7 — `label_sound`: a zero-syndrome word with label zero is a sum of stabilizer rows;
  tested by `labelOK` on the file (elimination of all rows, each output reduced to zero by an
  echelon basis of the stabilizer rows).  This replaces the solver's dimension count for the
  dual vectors: no property of the labels is assumed.
* C29-R8 — `mem_classList`: every sum of label pivots is in the list of classes.
* C29-R9 — `cosetQ_sound`, `cosetF_sound` on `frozen_le` (`Check29Chunk`): the coset search
  with the frozen-coordinate bound, with and without node budget.
* C29-R10 — `metric_sp`: the change of basis is a sequence of row additions.
* C29-R11 (`SectionDecoder`) is not used by the checker.

## What is trusted

The Lean kernel, the definitions of `Basic.lean`, the three standard axioms, and — for the
passage from this theorem to a statement about a file — the Lean compiler and runtime that
evaluate `checkInput` and `checkJob` natively, including Lean's JSON parser.
-/
import QEDVerify.Check29Geom

namespace QEDVerify.Check29

open QEDVerify

/-! ### Booleans as elements of `ZMod 2` -/

/-- `Bool` to `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bz_xor (p q : Bool) : bz (p ^^ q) = bz p + bz q := by
  cases p <;> cases q <;> decide

theorem bz_eq_zero {p : Bool} (h : bz p = 0) : p = false := by
  revert h
  cases p <;> decide

theorem bz_true_iff {p : Bool} {a : ZMod 2} (h : bz p = a) : p = true ↔ a ≠ 0 := by
  rw [← h]
  cases p <;> decide

/-! ### The mask of a word -/

/-- The value of `v` at qubit number `q` (zero outside the range). -/
def xAt {n : ℕ} (v : Fin n → ZMod 2) (q : ℕ) : ZMod 2 := if h : q < n then v ⟨q, h⟩ else 0

theorem xAt_val {n : ℕ} (v : Fin n → ZMod 2) (q : Fin n) : xAt v q.val = v q := by
  unfold xAt
  rw [dite_eq_left q.isLt]

/-- The XOR of the rows `g q` over the qubits `q < k` of the support of `v`. -/
def maskX (g : ℕ → ℕ) {n : ℕ} (v : Fin n → ZMod 2) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if xAt v k ≠ 0 then maskX g v k ^^^ g k else maskX g v k

theorem maskX_sp (g : ℕ → ℕ) {n : ℕ} (v : Fin n → ZMod 2) :
    ∀ k, Sp (fun a => ∃ q, q < k ∧ xAt v q ≠ 0 ∧ g q = a) (maskX g v k) := by
  intro k
  induction k with
  | zero => exact Sp.zero
  | succ k ih =>
    have ih' : Sp (fun a => ∃ q, q < k + 1 ∧ xAt v q ≠ 0 ∧ g q = a) (maskX g v k) :=
      Sp.mono (fun a ⟨q, hq, h1, h2⟩ => ⟨q, Nat.lt_succ_of_lt hq, h1, h2⟩) ih
    by_cases hx : xAt v k ≠ 0
    · have h1 : maskX g v (k + 1) = maskX g v k ^^^ g k := by
        show (if xAt v k ≠ 0 then maskX g v k ^^^ g k else maskX g v k) = _
        rw [ite_eq_left hx]
      rw [h1]
      exact Sp.xor ih' (Sp.of_mem ⟨k, Nat.lt_succ_self k, hx, rfl⟩)
    · have h1 : maskX g v (k + 1) = maskX g v k := by
        show (if xAt v k ≠ 0 then maskX g v k ^^^ g k else maskX g v k) = _
        rw [ite_eq_right hx]
      rw [h1]
      exact ih'

/-- Bit `i` of the mask, as a sum over the qubits. -/
theorem testBit_maskX (g : ℕ → ℕ) {n : ℕ} (v : Fin n → ZMod 2) (i : ℕ) :
    ∀ k, bz ((maskX g v k).testBit i) =
      ∑ q ∈ Finset.range k, if (g q).testBit i = true then xAt v q else 0 := by
  intro k
  induction k with
  | zero =>
    show bz ((0 : ℕ).testBit i) = _
    rw [Nat.zero_testBit, Finset.range_zero, Finset.sum_empty]
    rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases hx : xAt v k ≠ 0
    · have h1 : maskX g v (k + 1) = maskX g v k ^^^ g k := by
        show (if xAt v k ≠ 0 then maskX g v k ^^^ g k else maskX g v k) = _
        rw [ite_eq_left hx]
      rw [h1, Nat.testBit_xor, bz_xor, zmod2_ne_zero.1 hx]
      rfl
    · have h1 : maskX g v (k + 1) = maskX g v k := by
        show (if xAt v k ≠ 0 then maskX g v k ^^^ g k else maskX g v k) = _
        rw [ite_eq_right hx]
      have h0 : xAt v k = 0 := by
        by_contra h
        exact hx h
      rw [h1, h0, ite_self, add_zero]

/-! ### The rows `gen q` -/

theorem gen_facts {R : List (List ℕ)} {b : Base} (h : genOK R b = true) {q : ℕ} (hq : q < b.n) :
    b.g q < 2 ^ (b.n + b.m + b.nR) ∧
      (∀ q', q' < b.n → (b.g q).testBit q' = (q' == q)) ∧
      (∀ i, i < b.nR → (b.g q).testBit (b.n + b.m + i) = (rowAt R i).contains q) := by
  unfold genOK at h
  obtain ⟨h1, h2⟩ := and_true' (allR_iff.1 h q hq)
  obtain ⟨h3, h4⟩ := and_true' h1
  exact ⟨low_iff.1 h3, fun q' hq' => beq_iff_eq.1 (allR_iff.1 h4 q' hq'),
    fun i hi => beq_iff_eq.1 (allR_iff.1 h2 i hi)⟩

/-- Below `n` the mask of `v` is `v`. -/
theorem maskX_unit {R : List (List ℕ)} {b : Base} {n : ℕ} (hn : b.n = n)
    (hg : genOK R b = true) (v : Fin n → ZMod 2) (q' : Fin n) :
    (maskX b.g v n).testBit q'.val = true ↔ v q' ≠ 0 := by
  apply bz_true_iff
  rw [testBit_maskX]
  have h1 : ∀ q ∈ Finset.range n,
      (if (b.g q).testBit q'.val = true then xAt v q else 0) =
        if q'.val = q then xAt v q else 0 := by
    intro q hq
    have hq' : q < b.n := by
      rw [hn]
      exact Finset.mem_range.1 hq
    have hq'' : q'.val < b.n := by
      rw [hn]
      exact q'.isLt
    rw [(gen_facts hg hq').2.1 q'.val hq'']
    by_cases he : q'.val = q
    · rw [ite_eq_left he, ite_eq_left (beq_iff_eq.2 he)]
    · rw [ite_eq_right he, ite_eq_right (fun h => he (beq_iff_eq.1 h))]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 q'.isLt),
    xAt_val]

theorem vecOf_maskX {R : List (List ℕ)} {b : Base} {n : ℕ} (hn : b.n = n)
    (hg : genOK R b = true) (v : Fin n → ZMod 2) : vecOf n (maskX b.g v n) = v := by
  funext q
  show (if (maskX b.g v n).testBit q.val = true then (1 : ZMod 2) else 0) = v q
  by_cases hv : v q = 0
  · rw [ite_eq_right (fun h => (maskX_unit hn hg v q).1 h hv), hv]
  · rw [ite_eq_left ((maskX_unit hn hg v q).2 hv)]
    exact (zmod2_ne_zero.1 hv).symm

/-- The syndrome bits of the mask of a zero-syndrome word vanish. -/
theorem maskX_syn {R : List (List ℕ)} {b : Base} {n : ℕ} (hn : b.n = n)
    (hg : genOK R b = true) {v : Fin n → ZMod 2}
    (hv : v ∈ kerOf (fun i : Fin R.length => rowSet n (R.get i))) {i : ℕ} (hi : i < b.nR) :
    (maskX b.g v n).testBit (b.n + b.m + i) = false := by
  apply bz_eq_zero
  rw [testBit_maskX]
  have h1 : ∀ q ∈ Finset.range n,
      (if (b.g q).testBit (b.n + b.m + i) = true then xAt v q else 0) =
        if q ∈ rowAt R i then xAt v q else 0 := by
    intro q hq
    have hq' : q < b.n := by
      rw [hn]
      exact Finset.mem_range.1 hq
    rw [(gen_facts hg hq').2.2 i hi]
    by_cases he : q ∈ rowAt R i
    · rw [ite_eq_left he, ite_eq_left (List.contains_iff_mem.2 he)]
    · rw [ite_eq_right he, ite_eq_right (fun h => he (List.contains_iff_mem.1 h))]
  rw [Finset.sum_congr rfl h1,
    ← Fin.sum_univ_eq_sum_range (fun q => if q ∈ rowAt R i then xAt v q else 0) n]
  have h2 : (∑ q : Fin n, if q.val ∈ rowAt R i then xAt v q.val else 0) =
      parityOn (rowSet n (rowAt R i)) v := by
    unfold parityOn rowSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rw [xAt_val]
  rw [h2]
  exact parity_rowAt hv i

/-- The mask of a zero-syndrome word has no bit from position `n + m` on. -/
theorem maskX_lt {R : List (List ℕ)} {b : Base} {n : ℕ} (hn : b.n = n)
    (hg : genOK R b = true) {v : Fin n → ZMod 2}
    (hv : v ∈ kerOf (fun i : Fin R.length => rowSet n (R.get i))) :
    maskX b.g v n < 2 ^ (b.n + b.m) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases hlt : i < b.n + b.m + b.nR
  · have h1 := maskX_syn hn hg hv (show i - (b.n + b.m) < b.nR by omega)
    rw [show b.n + b.m + (i - (b.n + b.m)) = i by omega] at h1
    exact h1
  · apply Nat.testBit_lt_two_pow
    have h1 : maskX b.g v n < 2 ^ (b.n + b.m + b.nR) := by
      apply Sp.lt_two_pow _ (maskX_sp b.g v n)
      rintro a ⟨q, hq, -, rfl⟩
      exact (gen_facts hg (show q < b.n by rw [hn]; exact hq)).1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

/-! ### Labels: a zero-syndrome word with label zero is a sum of stabilizer rows -/

theorem vecOf_maskOf (n : ℕ) (row : List ℕ) :
    vecOf n (maskOf row) = indicator (rowSet n row) := by
  funext q
  show (if (maskOf row).testBit q.val = true then (1 : ZMod 2) else 0) =
    if q ∈ rowSet n row then 1 else 0
  by_cases h : q.val ∈ row
  · rw [ite_eq_left ((testBit_maskOf row q.val).2 h), ite_eq_left (mem_rowSet.2 h)]
  · rw [ite_eq_right (fun h' => h ((testBit_maskOf row q.val).1 h')),
      ite_eq_right (fun h' => h (mem_rowSet.1 h'))]

/-- The pivots of `stabPiv` are sums of stabilizer rows. -/
theorem stabPiv_sp (n : ℕ) (S : List (List ℕ)) :
    ∀ a, PivSet (stabPiv n S) a → Sp (fun a => ∃ row ∈ S, maskOf row = a) a := by
  intro a ha
  have h1 := foldl_add_sub (off := 0) (T := fun a => ∃ row ∈ S, maskOf row = a) (S.map maskOf)
    (St.init n)
    (fun r hr => by
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
      exact Sp.of_mem ⟨row, hrow, rfl⟩)
    (fun a ha => absurd ha (gens_init n a))
  exact h1 a (Or.inl ha)

theorem inSpan_sound {n : ℕ} {S : List (List ℕ)} {o : ℕ} (h : inSpan (stabPiv n S) o = true) :
    Sp (fun a => ∃ row ∈ S, maskOf row = a) o := by
  unfold inSpan at h
  have h1 := reduce_sp (stabPiv n S) 0 ((stabPiv n S).size + 1) o
  rw [beq_iff_eq.1 h, Nat.xor_zero] at h1
  exact Sp.trans (stabPiv_sp n S) h1

theorem spanAll_eq (b : Base) :
    spanAll b = ((List.range b.n).map b.g).foldl (St.add b.n) (St.init (b.m + b.nR)) := by
  unfold spanAll
  rw [List.foldl_map]

/-- C29-R7 in the form the checker uses. -/
theorem label_sound {f : CodeFile} {sec : Sec} {b : Base} (hn : b.n = f.n)
    (hgen : genOK (hRows f sec) b = true) (hlab : labelOK (sRows f sec) b = true)
    {v : Fin f.n → ZMod 2} (hlow : maskX b.g v f.n < 2 ^ f.n) :
    v ∈ rowSpace (stabs f sec) := by
  unfold labelOK at hlab
  obtain ⟨hb, houts⟩ := and_true' hlab
  have hbad : (spanAll b).bad = false := by
    cases h : (spanAll b).bad with
    | false => rfl
    | true =>
      rw [h] at hb
      exact absurd hb (by decide)
  have hinv : Inv b.n (spanAll b) := by
    rw [spanAll_eq]
    exact foldl_add_inv _ _ (inv_init _ _)
  have hrows : ∀ q, q < b.n → Sp (Gens (spanAll b)) (b.g q) := by
    intro q hq
    have hbad' := hbad
    rw [spanAll_eq] at hbad' ⊢
    exact (foldl_add _ _ hbad').2.2 (b.g q) (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)
  -- the mask is a XOR of pivots and outputs
  have hX : Sp (Gens (spanAll b)) (maskX b.g v f.n) := by
    apply Sp.trans _ (maskX_sp b.g v f.n)
    rintro a ⟨q, hq, -, rfl⟩
    exact hrows q (by rw [hn]; exact hq)
  obtain ⟨y, z, hy, hz, hxyz⟩ := Sp.split hX
  have hzlt : z < 2 ^ b.n := Sp.lt_two_pow hinv.outs hz
  have hylt : y < 2 ^ (b.n + 0) := by
    have h1 : y = maskX b.g v f.n ^^^ z := by
      rw [hxyz, xor_xor_cancel]
    rw [h1, Nat.add_zero, hn]
    rw [hn] at hzlt
    exact Nat.xor_lt_two_pow hlow hzlt
  -- no pivot can occur
  have hy0 : y = 0 := by
    apply Sp.eq_zero_of_empty _ (ech_low hinv.ech 0 hy hylt)
    rintro a ⟨-, j, hj, -⟩
    exact absurd hj (Nat.not_lt_zero j)
  rw [hy0, Nat.zero_xor] at hxyz
  -- every output is a sum of stabilizer rows
  have hz' : Sp (fun a => ∃ row ∈ sRows f sec, maskOf row = a) z := by
    apply Sp.trans _ hz
    intro o ho
    exact inSpan_sound (List.all_eq_true.1 houts o ho)
  have hmem : vecOf f.n z ∈ rowSpace (stabs f sec) := by
    apply sp_vecOf_mem _ hz'
    rintro a ⟨row, hrow, rfl⟩
    rw [vecOf_maskOf]
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hrow
    have : indicator (rowSet f.n row) = indicator (stabs f sec ⟨i, hi⟩) := by
      show _ = indicator (rowSet f.n ((sRows f sec).get ⟨i, hi⟩))
      rw [List.get_eq_getElem, hget]
    rw [this]
    exact Submodule.subset_span (s := Set.range fun i => indicator (stabs f sec i)) ⟨⟨i, hi⟩, rfl⟩
  rw [← hxyz, vecOf_maskX hn hgen v] at hmem
  exact hmem

/-! ### Commutation -/

theorem nodup_of_nodupB : ∀ (l : List ℕ), nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: r, h => by
    have h' : (!r.contains x && nodupB r) = true := h
    obtain ⟨h1, h2⟩ := and_true' h'
    refine List.nodup_cons.2 ⟨?_, nodup_of_nodupB r h2⟩
    intro hx
    rw [List.contains_iff_mem.2 hx] at h1
    exact Bool.false_ne_true h1

theorem parityOn_indicator' {Q : Type} [Fintype Q] [DecidableEq Q] (s t : Finset Q) :
    parityOn s (indicator t) = ((s ∩ t).card : ZMod 2) := by
  unfold parityOn indicator
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_rowSet {N : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ q ∈ l, q < N) :
    (rowSet N l).card = l.length := by
  have hmap : (rowSet N l).map Fin.valEmbedding = l.toFinset := by
    ext n
    rw [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_rowSet.1 hq
    · intro hn
      exact ⟨⟨n, hlt n hn⟩, mem_rowSet.2 hn, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, List.toFinset_card_of_nodup hnd]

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

/-- The overlap of two rows is even if the count on the lists is. -/
theorem inter_even {N : ℕ} {a b : List ℕ} (hnd : a.Nodup) (hlt : ∀ q ∈ a, q < N)
    (hcnt : (a.countP fun q => b.contains q) % 2 = 0) :
    (((rowSet N a ∩ rowSet N b).card : ℕ) : ZMod 2) = 0 := by
  rw [rowSet_inter, card_rowSet (hnd.filter _) (fun q hq => hlt q (List.mem_filter.1 hq).1),
    ← List.countP_eq_length_filter, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hcnt

theorem rows_ok {n : ℕ} {rows : List (List ℕ)}
    (h : (rows.all fun r => nodupB r && r.all fun q => decide (q < n)) = true) :
    ∀ r ∈ rows, r.Nodup ∧ ∀ q ∈ r, q < n := by
  intro r hr
  obtain ⟨h1, h2⟩ := and_true' (List.all_eq_true.1 h r hr)
  exact ⟨nodup_of_nodupB r h1, fun q hq => of_decide_eq_true (List.all_eq_true.1 h2 q hq)⟩

theorem comm_of_commOK {f : CodeFile} (h : commOK f = true) (sec : Sec) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 := by
  unfold commOK at h
  obtain ⟨h12, h3⟩ := and_true' h
  obtain ⟨h1, h2⟩ := and_true' h12
  have hx := rows_ok h1
  have hcnt : ∀ r ∈ f.hx, ∀ r' ∈ f.hz, (r.countP fun q => r'.contains q) % 2 = 0 := by
    intro r hr r' hr'
    exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 r hr) r' hr')
  intro i k
  cases sec with
  | Z =>
    show parityOn (rowSet f.n (f.hx.get i)) (indicator (rowSet f.n (f.hz.get k))) = 0
    rw [parityOn_indicator']
    exact inter_even (hx _ (List.get_mem f.hx i)).1 (hx _ (List.get_mem f.hx i)).2
      (hcnt _ (List.get_mem f.hx i) _ (List.get_mem f.hz k))
  | X =>
    show parityOn (rowSet f.n (f.hz.get i)) (indicator (rowSet f.n (f.hx.get k))) = 0
    rw [parityOn_indicator', Finset.inter_comm]
    exact inter_even (hx _ (List.get_mem f.hx k)).1 (hx _ (List.get_mem f.hx k)).2
      (hcnt _ (List.get_mem f.hx k) _ (List.get_mem f.hz i))

/-! ### Counting bits and weight -/

theorem cntR_card (p : ℕ → Bool) :
    ∀ k, cntR p k = ((Finset.range k).filter fun i => p i = true).card := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show cntR p k + (if p k = true then 1 else 0) = _
    rw [Finset.range_add_one, Finset.filter_insert, ih]
    by_cases hp : p k = true
    · rw [ite_eq_left hp, ite_eq_left hp, Finset.card_insert_of_notMem]
      intro h
      exact absurd (Finset.mem_range.1 (Finset.mem_filter.1 h).1) (Nat.lt_irrefl k)
    · rw [ite_eq_right hp, ite_eq_right hp, Nat.add_zero]

/-- The bits of a mask below `2 ^ n` are counted by the weight of its vector. -/
theorem cnt_le_wt {n NB μ : ℕ} (hμ : μ < 2 ^ n) :
    cntR (fun i => μ.testBit i) NB ≤ wt (vecOf n μ) := by
  rw [cntR_card]
  unfold wt
  rw [← Finset.card_map Fin.valEmbedding]
  apply Finset.card_le_card
  intro i hi
  have hbit : μ.testBit i = true := (Finset.mem_filter.1 hi).2
  have hin : i < n := by
    by_contra hcon
    have h1 : μ < 2 ^ i :=
      Nat.lt_of_lt_of_le hμ (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hcon))
    rw [Nat.testBit_lt_two_pow h1] at hbit
    exact Bool.false_ne_true hbit
  rw [Finset.mem_map]
  refine ⟨⟨i, hin⟩, ?_, rfl⟩
  rw [mem_supp]
  show (if μ.testBit i = true then (1 : ZMod 2) else 0) ≠ 0
  rw [ite_eq_left hbit]
  exact one_ne_zero

theorem vecOf_lowBits (n w : ℕ) : vecOf n (lowBits n w) = vecOf n w := by
  funext q
  show (if (lowBits n w).testBit q.val = true then (1 : ZMod 2) else 0) =
    if w.testBit q.val = true then 1 else 0
  rw [testBit_lowBits, decide_eq_true q.isLt, Bool.true_and]

/-! ### The parts of `checkInput` and of the jobs -/

theorem checkInput_parts {f : CodeFile} {sec : Sec} (h : checkInput f sec = true) :
    (mkBase f sec).n = f.n ∧ (mkBase f sec).nR = (hRows f sec).length ∧
      (mkBase f sec).n ≤ 60 * (mkBase f sec).nw ∧
      geomOK (hRows f sec) (mkBase f sec) = true ∧ genOK (hRows f sec) (mkBase f sec) = true ∧
      labelOK (sRows f sec) (mkBase f sec) = true ∧ commOK f = true := by
  unfold checkInput at h
  obtain ⟨h1, hcomm⟩ := and_true' h
  obtain ⟨h2, hlab⟩ := and_true' h1
  obtain ⟨h3, hgen⟩ := and_true' h2
  obtain ⟨h4, hgeom⟩ := and_true' h3
  obtain ⟨h5, hnw⟩ := and_true' h4
  obtain ⟨hn, hR⟩ := and_true' h5
  exact ⟨beq_iff_eq.1 hn, beq_iff_eq.1 hR, of_decide_eq_true hnw, hgeom, hgen, hlab, hcomm⟩

/-- The checks and the stabilizers of the sector commute, for a file that passes
`checkInput`. -/
theorem check29_comm {f : CodeFile} {sec : Sec} (h : checkInput f sec = true) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 :=
  comm_of_commOK (checkInput_parts h).2.2.2.2.2.2 sec

theorem job_zero {c : Ctx} (h : (jobStats c 0).bad = 0) : coverOK c = true := by
  have hdef : jobStats c 0 = if coverOK c = true then {} else { bad := 1 } := rfl
  by_contra hc
  rw [hdef, ite_eq_right hc] at h
  exact absurd h (by decide)

theorem job_succ {c : Ctx} {j : ℕ} {A : List ℕ} (hA : c.cover[j]? = some A)
    (h : (jobStats c (j + 1)).bad = 0) : (runA c A).bad = 0 := by
  have hdef : jobStats c (j + 1) =
      match c.cover[j]? with
      | some A => runA c A
      | none => {} := rfl
  rw [hdef, hA] at h
  exact h

/-! ### The theorem -/

/-- The statement for one sector, from the parts of `checkInput` and the jobs. -/
theorem sound_core {f : CodeFile} {sec : Sec} {W : ℕ} (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsLogical v → W < wt v := by
  intro v hlog
  by_contra hW
  have hWv : wt v ≤ W := Nat.le_of_not_lt hW
  obtain ⟨hn, hR, hnw, hgeom, hgen, hlab, -⟩ := checkInput_parts hin
  have hker : v ∈ kerOf (fun i : Fin (hRows f sec).length => rowSet f.n ((hRows f sec).get i)) :=
    hlog.1
  -- the jobs
  have hjob : ∀ j, j < (mkCtx f W sec).cover.length + 1 → (jobStats (mkCtx f W sec) j).bad = 0 :=
    fun j hj => beq_iff_eq.1 (hjobs j hj)
  have hcov := job_zero (hjob 0 (Nat.succ_pos _))
  unfold coverOK at hcov
  obtain ⟨hdfs, hlen⟩ := and_true' hcov
  have hdfs' : covDFS (List.range (mkBase f sec).N) (W / 3) ((mkCtx f W sec).cover.map maskOf) =
      true := hdfs
  -- the occupied patches of both layers lie in blocks
  have hocc : ∀ l, l < 2 → ∃ A ∈ (mkCtx f W sec).cover,
      ∀ q : Fin f.n, v q ≠ 0 → (mkBase f sec).patch l q.val ∈ A := by
    intro l hl
    have h3 := three_mul_occ_le hn hgeom hker hl
    have hcard : (occ (mkBase f sec) l v).card ≤ W / 3 := by omega
    have hlt : ∀ t ∈ occ (mkBase f sec) l v, t < (mkBase f sec).N := by
      intro t ht
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
      exact (geom_qubit hgeom hl (show q.val < (mkBase f sec).n by rw [hn]; exact q.isLt)).2.2.1
    obtain ⟨A, hA, hAt⟩ := exists_block hdfs' _ hlt hcard
    exact ⟨A, hA, fun q hq => hAt _ (Finset.mem_image_of_mem _ (mem_supp.2 hq))⟩
  obtain ⟨A, hA, hAv⟩ := hocc 0 (by decide)
  obtain ⟨B, hB, hBv⟩ := hocc 1 (by decide)
  have hBlen : B.length = (mkCtx f W sec).p := beq_iff_eq.1 (List.all_eq_true.1 hlen B hB)
  -- the job of `A` reaches `B`
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hA
  have hrun := job_succ (c := mkCtx f W sec) (j := j) (A := A)
    (by rw [List.getElem?_eq_getElem hj, hget]) (hjob (j + 1) (Nat.succ_lt_succ hj))
  have hinsp := visit_sound _ _ _ _ _ hrun B hB hBlen
  have hinv : Inv (mkBase f sec).n
      (B.foldl (stepB (mkBase f sec).n (rowsAB (mkBase f sec) A))
        (St.init ((mkBase f sec).m + (mkBase f sec).nR))) :=
    stepB_inv _ B _ (inv_init _ _)
  obtain ⟨hbad, hrect⟩ := inspect_sound hnw hinv hinsp
  obtain ⟨-, -, hrows⟩ := stepB_fold _ B _ hbad
  -- the mask of `v` is a XOR of pivots and outputs of that state
  have hX : Sp (Gens (B.foldl (stepB (mkBase f sec).n (rowsAB (mkBase f sec) A))
      (St.init ((mkBase f sec).m + (mkBase f sec).nR)))) (maskX (mkBase f sec).g v f.n) := by
    apply Sp.trans _ (maskX_sp (mkBase f sec).g v f.n)
    rintro a ⟨q, hq, hvq, rfl⟩
    have hvq' : v ⟨q, hq⟩ ≠ 0 := by
      have h1 := xAt_val v ⟨q, hq⟩
      rw [← h1]
      exact hvq
    have hqn : q < (mkBase f sec).n := by
      rw [hn]
      exact hq
    have hpa : (mkBase f sec).pa.getD q 0 ∈ A := hAv ⟨q, hq⟩ hvq'
    have hpb : (mkBase f sec).pb.getD q 0 ∈ B := hBv ⟨q, hq⟩ hvq'
    have hN : (mkBase f sec).pb.getD q 0 < (mkBase f sec).N :=
      (geom_qubit hgeom (show 1 < 2 by decide) hqn).2.2.1
    exact hrows _ hpb _ (mem_rowsAB hqn hpa hN)
  obtain ⟨y, z, hy, hz, hxyz⟩ := Sp.split hX
  have hzlt : z < 2 ^ (mkBase f sec).n := Sp.lt_two_pow hinv.outs hz
  have hXlt := maskX_lt hn hgen hker
  have hylt : y < 2 ^ ((mkBase f sec).n + (mkBase f sec).m) := by
    have h1 : y = maskX (mkBase f sec).g v f.n ^^^ z := by
      rw [hxyz, xor_xor_cancel]
    rw [h1]
    exact Nat.xor_lt_two_pow hXlt
      (Nat.lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
  have hy' := ech_low hinv.ech (mkBase f sec).m hy hylt
  rcases hrect y z hy' hz with h1 | h1
  · -- label zero: a stabilizer
    apply hlog.2
    apply label_sound hn hgen hlab
    rw [hxyz, ← hn]
    exact Nat.xor_lt_two_pow h1 hzlt
  · -- more than `W` bits
    have hμ : lowBits (mkBase f sec).n y ^^^ z = lowBits (mkBase f sec).n
        (maskX (mkBase f sec).g v f.n) := by
      rw [hxyz, lowBits_xor, lowBits_of_lt hzlt]
    rw [hμ, hn] at h1
    have h1' : W < cntR (fun i => (lowBits f.n (maskX (mkBase f sec).g v f.n)).testBit i)
        (60 * (mkBase f sec).nw) := h1
    have h2 := cnt_le_wt (NB := 60 * (mkBase f sec).nw)
      (lowBits_lt f.n (maskX (mkBase f sec).g v f.n))
    rw [vecOf_lowBits, vecOf_maskX hn hgen v] at h2
    omega

/-- **Soundness of the checker.**  If the input test of sector `sec` and every job of the sector
at cutoff `W` return `true`, the sector has no nontrivial logical operator of weight `≤ W`. -/
theorem check29_sound (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) (check29_comm hin)).IsLogical v →
      W < wt v :=
  sound_core hin hjobs (check29_comm hin)

/-- The same as an exclusion statement (`Sector.Excluded`). -/
theorem check29_excluded (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    (Sector.ofChecks (checks f sec) (stabs f sec) (check29_comm hin)).Excluded W :=
  check29_sound f W sec hin hjobs

end QEDVerify.Check29

/-! ## Axiom audit -/

#print axioms QEDVerify.Check29.check29_comm
#print axioms QEDVerify.Check29.check29_sound
#print axioms QEDVerify.Check29.check29_excluded
