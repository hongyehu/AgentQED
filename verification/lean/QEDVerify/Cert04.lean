/-
code4 — the four-dimensional toric code with period L = 6 (n = 7776 qubits): a machine-checked
certificate that its distance is 36, tied to the input file.

WHAT IS CLAIMED

Input: `verification/lean/data/code4.json`, 385178 bytes
(`n`, `hx` and `hz` as in `codes/bench5/code4.json`).  Its fields `hx` and `hz` are two
lists of 5184 rows; a row is a list of six qubit numbers in 0 … 7775.  In Lean:

  hx4, hz4 : Fin 5184 → Finset (Fin 7776)      row i ↦ the set of qubits listed in row i

A Pauli operator of Z type is described by its support `v : Fin 7776 → ZMod 2`; its weight
`wt v` is the number of qubits it acts on.  With `Sector.ofChecks hx4 hz4 comm4`
(`Basic.lean`):

  * zero syndrome   `v ∈ K`: `v` has even overlap with every row of `hx`
                             (the operator commutes with every X-check);
  * stabilizer      `v ∈ S`: `v` is a sum (mod 2) of rows of `hz`;
  * logical         `IsLogical v`: zero syndrome and not a stabilizer.

For X type the roles of `hx` and `hz` are exchanged (`Sector.ofChecks hz4 hx4 comm4'`).
`comm4`, `comm4'` are the CSS condition `hx · hzᵀ = 0`, proved for the file.

Final theorems (no hypotheses, no `sorry`):

  code4_dZ_ge    : ∀ v, (Sector.ofChecks hx4 hz4 comm4).IsLogical v → 36 ≤ wt v
  code4_dX_ge    : ∀ v, (Sector.ofChecks hz4 hx4 comm4').IsLogical v → 36 ≤ wt v
  code4_attained : ∃ v, (Sector.ofChecks hx4 hz4 comm4).IsLogical v ∧ wt v = 36

so d_Z ≥ 36, d_X ≥ 36 and d_Z ≤ 36: the distance is 36.  Also proved:

  code4_witness    : the support in `data/code4_answer.json` (field `witness_support`, sector Z)
                     is a Z-type logical of weight 36 — this is the `v` of `code4_attained`;
  code4_attained_X : an X-type logical of weight 36 exists;
  code4_k          : dim K = dim S + 6 for the file (six logical qubits);
  rank_hx4, rank_hz4, rank_edge_rows, rank_cube_rows : all four ranks are 3885
                     (the last two were the `sorry`s of `Code04_Open.lean`).

HOW IT IS PROVED

1. Reading.  The file is embedded with `include_str "../data/code4.json"` and parsed by
   Lean's JSON parser `Lean.Json.parse` (`hxRows`, `hzRows`).  `file_wellformed`: the text
   has 385178 bytes, parses, `name = "code4"`, `n = 7776`, 5184 + 5184 rows, every row six
   distinct numbers below 7776.
2. The file is the cell model (`match_hx`, `match_hz` → `range_hx4`, `range_hz4` → `modelZ`,
   `modelX`).  Qubit `6·(x₀ + 6x₁ + 6²x₂ + 6³x₃) + p` is the square face at the vertex
   `x ∈ (ℤ/6)⁴` with orientation `p ∈ (01, 02, 03, 12, 13, 23)`.  Row `4w + i` of `hx` is the
   edge row `E(x, i)` and row `4w + t` of `hz` is the cube row `C(x, 3 − t)`, where `x` is
   the `w`-th vertex in the file's order; conversely every edge row and every cube row
   occurs.  This is a comparison of 4 × 5184 six-element sets, done by evaluation.  It
   discharges `Code04.IsToricModel` in sector Z; sector X follows by the duality
   `(x, P) ↦ (−x, Pᶜ)` (`Code04.numbered_model_X`), with no further computation.
3. Dimension (`hdim6`).  `Code04.lean` needs `dim Z = dim B + 6` (cycles / boundaries).
   `≥` is mathematics: six slice parities, dual to six coordinate planes
   (`toric_finrank_ge`).  `≤` is `rank hx ≥ 3885` (then `dim Z = 7776 − rank hx ≤ 3891`, and
   `rank hz = rank hx` by the duality).  The rank bound is not an elimination: `famList`
   names 3885 rows of `hx`, each with a pivot qubit, in an order such that every pivot
   lies in its own row and in no later row (`fam_ok`; a 3885 × 3885 table of membership
   tests).  Such rows are independent (`tri_length_le_finrank`, proved).  The family is the
   standard discrete gradient on the torus: the edge `(x, i)` is paired with the face
   `(x, {i, a})`, `a` the first axis with `x_a ≠ 0`, whenever `a ≠ i`.
4. `Code04.lean` (fibre-parity chain): a cycle that is not a boundary has odd parity on 36
   pairwise disjoint slices, hence weight ≥ 36; a coordinate plane has weight 36.

WHAT IS TRUSTED

* The Lean kernel, for every proof step, with the standard axioms `propext`,
  `Classical.choice`, `Quot.sound`.
* `native_decide`, in exactly five theorems, all of which evaluate data read from the
  embedded files:

    file_wellformed   shape of `code4.json`                 (not used by the final theorems)
    match_hx          rows of `hx` = edge rows              (dZ, dX, attained)
    match_hz          rows of `hz` = cube rows              (dZ, dX, attained)
    fam_ok            the 3885 pivots are triangular        (dZ, dX)
    match_witness     the agent's support = the plane Π₀₁   (attained)

  In Lean v4.36 `native_decide` compiles `decide p`, runs it, and, if the result is `true`,
  records the axiom `<theorem>._native.native_decide.ax_1_1 : decide p = true` (this
  replaces the former `Lean.ofReduceBool` / `Lean.trustCompiler`); these axioms are what
  `#print axioms` lists at the end of this file.  The kernel does not re-run the
  computation.  Trusted as a result: the Lean compiler and its IR interpreter, the runtime
  (arrays, strings, big numbers), the compiled code of the functions evaluated — among them
  `Lean.Json.parse` — and the elaborator step that adds the axiom only after the evaluation
  has returned `true`.
  Kernel evaluation (`decide`) is not feasible here: it would have to run the JSON parser
  on a 385 kB string inside the kernel.  Controls: with any of `3885 → 3886`, the family
  reversed, one more row added, the axes shifted, or `hz` in place of `hx`, the same
  tactic reports "evaluated that the proposition is false".
* The JSON parser also fixes the meaning of "the rows of the file": `hx4`, `hz4` are by
  definition what `Lean.Json.parse` returns for `hx`, `hz`.
* That `include_str` reads the intended `data/code4.json` at compile time.
  `file_wellformed` checks its byte count and the structure described above.

The attribute `@[irreducible]` on the data definitions has no logical content: it stops
the elaborator from trying to evaluate them symbolically.

NOT covered: anything about the agent's program (`torus.py`) — this certificate does not
use it.
-/
import QEDVerify.Code04

set_option linter.unusedSectionVars false

namespace QEDVerify.Cert04

open Finset QEDVerify.Code04

/-! ## 1. The input file, read inside Lean -/

/-- The text of `verification/lean/data/code4.json`, embedded at compile time. -/
@[irreducible] def code4Text : String := include_str "../data/code4.json"

/-- The text of `verification/lean/data/code4_answer.json` (the agent's answer). -/
@[irreducible] def answerText : String := include_str "../data/code4_answer.json"

/-- The field `key` of the JSON object written in `text`. -/
def fieldOf (text key : String) : Except String Lean.Json :=
  Lean.Json.parse text >>= fun j => j.getObjVal? key

/-- A JSON array of natural numbers as a list. -/
def natList (j : Lean.Json) : Except String (List Nat) :=
  j.getArr? >>= fun a => (a.mapM fun x => x.getNat?) >>= fun r => pure r.toList

/-- The field `key`, read as a list of rows, each row a list of natural numbers.
(If the text is not JSON of this shape the result is empty; the theorems below would then
fail to check.) -/
def parseRows (text key : String) : Array (List Nat) :=
  ((fieldOf text key >>= fun f => f.getArr? >>= fun a => a.mapM natList).toOption).getD #[]

/-- The field `key`, read as a list of natural numbers. -/
def parseNatList (text key : String) : List Nat :=
  ((fieldOf text key >>= natList).toOption).getD []

/-- The field `key`, read as a natural number. -/
def parseNat (text key : String) : Option Nat :=
  (fieldOf text key >>= fun f => f.getNat?).toOption

/-- The field `key`, read as a string. -/
def parseStr (text key : String) : Option String :=
  (fieldOf text key >>= fun f => f.getStr?).toOption

/-- The rows of the field `"hx"` of `code4.json`. -/
@[irreducible] def hxRows : Array (List Nat) := parseRows code4Text "hx"

/-- The rows of the field `"hz"` of `code4.json`. -/
@[irreducible] def hzRows : Array (List Nat) := parseRows code4Text "hz"

/-- Row `i` of `"hx"` as a list of qubit numbers. -/
def hxList (i : Nat) : List Nat := hxRows.getD i []

/-- Row `i` of `"hz"` as a list of qubit numbers. -/
def hzList (i : Nat) : List Nat := hzRows.getD i []

/-- **The X-checks of the file.**  Check `i` is the set of qubits `q ∈ {0, …, 7775}` whose
number is listed in row `i` of `"hx"`. -/
def hx4 (i : Fin 5184) : Finset (Fin 7776) := univ.filter fun q => q.val ∈ hxList i.val

/-- **The Z-checks of the file.**  Check `i` is the set of qubits whose number is listed in
row `i` of `"hz"`. -/
def hz4 (i : Fin 5184) : Finset (Fin 7776) := univ.filter fun q => q.val ∈ hzList i.val

theorem mem_hx4 (i : Fin 5184) (q : Fin 7776) : q ∈ hx4 i ↔ q.val ∈ hxList i.val := by
  unfold hx4
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ q)

theorem mem_hz4 (i : Fin 5184) (q : Fin 7776) : q ∈ hz4 i ↔ q.val ∈ hzList i.val := by
  unfold hz4
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ q)

/-- A row of the file is well formed: six distinct qubit numbers, all below 7776. -/
def RowOK (l : List Nat) : Prop := l.length = 6 ∧ l.Nodup ∧ ∀ k ∈ l, k < 7776

instance : DecidablePred RowOK := fun l =>
  inferInstanceAs (Decidable (l.length = 6 ∧ l.Nodup ∧ ∀ k ∈ l, k < 7776))

/-- **The file has the expected shape** (`native_decide`): the text has 385178 bytes, it
parses as JSON, its name is `code4`, `n = 7776`, and `hx`, `hz` have 5184 rows each, every
row being six distinct qubit numbers below 7776.  So `hx4`, `hz4` lose nothing of the
file's two matrices. -/
theorem file_wellformed :
    code4Text.utf8ByteSize = 385178 ∧
      parseStr code4Text "name" = some "code4" ∧ parseNat code4Text "n" = some 7776 ∧
      hxRows.size = 5184 ∧ hzRows.size = 5184 ∧
      (∀ i : Fin 5184, RowOK (hxList i.val)) ∧ (∀ i : Fin 5184, RowOK (hzList i.val)) := by
  native_decide

/-! ## 2. The file is the cell model -/

/-- The numbering `6·(x₀ + 6x₁ + 6²x₂ + 6³x₃) + p` of the faces, as a bijection onto
`{0, …, 7775}` (`Code04.enc` for `L = 6`). -/
noncomputable abbrev encN : Face (ZMod 6) ≃ Fin 7776 := enc 6

/-- The vertex whose position in the file's row order is `w` (`x₀` varies slowest). -/
def vtx (w : Nat) : Fin 4 → ZMod 6 :=
  ![((w / 216 : ℕ) : ZMod 6), ((w / 36 : ℕ) : ZMod 6), ((w / 6 : ℕ) : ZMod 6), ((w : ℕ) : ZMod 6)]

/-- The position of the vertex `x` in the file's row order. -/
def widx (x : Fin 4 → ZMod 6) : Nat :=
  (x 3).val + 6 * ((x 2).val + 6 * ((x 1).val + 6 * (x 0).val))

/-- An axis from a number. -/
def axisOf (r : Nat) : Fin 4 := ⟨r % 4, Nat.mod_lt _ (by decide)⟩

/-- The row index `4·w + a`. -/
def rowIdx (w a : Nat) : Fin 5184 := ⟨(4 * w + a) % 5184, Nat.mod_lt _ (by decide)⟩

/-- **Rows of `hx` = edge rows** (`native_decide`).  Row `4w + i` of `hx` lists exactly the
numbers of the six faces of the edge row `E(x, i)`, `x` the `w`-th vertex; and conversely
every edge row is the row of `hx` at its index. -/
theorem match_hx :
    (∀ i : Fin 5184, (hxList i.val).toFinset
        = (Erow (R := ZMod 6) (vtx (i.val / 4), axisOf i.val)).image (fnum 6)) ∧
      (∀ p : (Fin 4 → ZMod 6) × Fin 4, (hxList (rowIdx (widx p.1) p.2.val).val).toFinset
        = (Erow p).image (fnum 6)) := by
  native_decide

/-- **Rows of `hz` = cube rows** (`native_decide`).  Row `4w + t` of `hz` lists exactly the
numbers of the six faces of the cube row `C(y, 3 − t)`, `y` the `w`-th vertex; and
conversely. -/
theorem match_hz :
    (∀ i : Fin 5184, (hzList i.val).toFinset
        = (Crow (R := ZMod 6) (vtx (i.val / 4), axisOf (3 - i.val % 4))).image (fnum 6)) ∧
      (∀ p : (Fin 4 → ZMod 6) × Fin 4, (hzList (rowIdx (widx p.1) (3 - p.2.val)).val).toFinset
        = (Crow p).image (fnum 6)) := by
  native_decide

/-- A list of qubit numbers that equals the set of numbers of the faces in `s` describes
the set `s` written in the numbering `encN`. -/
theorem row_eq_map {l : List ℕ} {s : Finset (Face (ZMod 6))}
    (h : l.toFinset = s.image (fnum 6)) :
    (univ.filter fun q : Fin 7776 => q.val ∈ l) = s.map encN.toEmbedding := by
  ext q
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_, hq⟩
    have h1 : q.val ∈ s.image (fnum 6) := by
      rw [← h]
      exact List.mem_toFinset.2 hq
    obtain ⟨f, hf, hfq⟩ := Finset.mem_image.1 h1
    exact ⟨f, hf, Fin.ext ((enc_val 6 f).trans hfq)⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : fnum 6 f ∈ l.toFinset := by
      rw [h]
      exact Finset.mem_image_of_mem _ hf
    exact List.mem_toFinset.1 h1

/-- The set of X-checks of the file is the set of edge rows in the numbering `6v + p`. -/
theorem range_hx4 :
    Set.range hx4
      = Set.range fun p : (Fin 4 → ZMod 6) × Fin 4 => (Erow p).map encN.toEmbedding := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(vtx (i.val / 4), axisOf i.val), (row_eq_map (match_hx.1 i)).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨rowIdx (widx p.1) p.2.val, row_eq_map (match_hx.2 p)⟩

/-- The set of Z-checks of the file is the set of cube rows in the numbering `6v + p`. -/
theorem range_hz4 :
    Set.range hz4
      = Set.range fun p : (Fin 4 → ZMod 6) × Fin 4 => (Crow p).map encN.toEmbedding := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(vtx (i.val / 4), axisOf (3 - i.val % 4)), (row_eq_map (match_hz.1 i)).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨rowIdx (widx p.1) (3 - p.2.val), row_eq_map (match_hz.2 p)⟩

section Transfer

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
variable {N : Type*} [Fintype N] [DecidableEq N]

/-- `IsToricModel` depends only on the sets of rows. -/
theorem isToricModel_of_range_eq {ι κ ι' κ' : Type*} {enc : Face R ≃ N}
    {checks : ι → Finset N} {stabs : κ → Finset N} {checks' : ι' → Finset N}
    {stabs' : κ' → Finset N} (h : IsToricModel enc checks stabs)
    (hc : Set.range checks' = Set.range checks) (hs : Set.range stabs' = Set.range stabs) :
    IsToricModel enc checks' stabs' where
  checks_eq := by
    rw [hc]
    exact h.checks_eq
  stabs_sub := by
    rw [hs]
    exact h.stabs_sub
  stabs_span := fun p => by
    rw [rowSpace_eq_of_range_eq hs]
    exact h.stabs_span p

theorem range_map_eq {ι κ Q Q' : Type*} (f : Finset Q → Finset Q') {H : ι → Finset Q}
    {H' : κ → Finset Q} (h : Set.range H = Set.range H') :
    Set.range (fun i => f (H i)) = Set.range (fun k => f (H' k)) := by
  rw [Set.range_comp' f H, Set.range_comp' f H', h]

end Transfer

/-- **Sector Z of the file is the model**: X-checks = edge rows, Z-checks = cube rows. -/
theorem modelZ : IsToricModel encN hx4 hz4 :=
  isToricModel_of_range_eq (numbered_model_Z 6) range_hx4 range_hz4

/-- **Sector X of the file is the model** after the duality `(x, P) ↦ (−x, Pᶜ)`. -/
theorem modelX : IsToricModel encN (fun k => (hz4 k).map (dualN 6).toEmbedding)
    (fun k => (hx4 k).map (dualN 6).toEmbedding) :=
  isToricModel_of_range_eq (numbered_model_X 6)
    (range_map_eq (fun s => s.map (dualN 6).toEmbedding) range_hz4)
    (range_map_eq (fun s => s.map (dualN 6).toEmbedding) range_hx4)

/-! ## 3. A rank lower bound from a triangular family of rows -/

section Triangular

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {ι : Type*}

/-- A list of (row, pivot) pairs is *triangular*: every pivot lies in its own row and in
none of the rows listed after it. -/
def Tri (mem : ι → Q → Prop) : List (ι × Q) → Prop
  | [] => True
  | p :: rest => mem p.1 p.2 ∧ (∀ p' ∈ rest, ¬ mem p'.1 p.2) ∧ Tri mem rest

instance Tri.instDecidable (mem : ι → Q → Prop) [∀ i q, Decidable (mem i q)] :
    (l : List (ι × Q)) → Decidable (Tri mem l)
  | [] => isTrue trivial
  | p :: rest =>
    haveI := Tri.instDecidable mem rest
    inferInstanceAs (Decidable (mem p.1 p.2 ∧ (∀ p' ∈ rest, ¬ mem p'.1 p.2) ∧ Tri mem rest))

/-- Triangularity depends only on the membership relation. -/
theorem Tri.of_iff {mem mem' : ι → Q → Prop} (hm : ∀ i q, mem i q ↔ mem' i q)
    (l : List (ι × Q)) (h : Tri mem l) : Tri mem' l := by
  induction l with
  | nil => exact trivial
  | cons p rest ih =>
    have h' : mem p.1 p.2 ∧ (∀ p' ∈ rest, ¬ mem p'.1 p.2) ∧ Tri mem rest := h
    obtain ⟨h1, h2, h3⟩ := h'
    show mem' p.1 p.2 ∧ (∀ p' ∈ rest, ¬ mem' p'.1 p.2) ∧ Tri mem' rest
    exact ⟨(hm _ _).1 h1, fun p' hp' hc => h2 p' hp' ((hm _ _).2 hc), ih h3⟩

/-- The rows of a triangular list are linearly independent: their span has dimension at
least the length of the list.  (Each row has a coordinate, its pivot, at which all later
rows vanish; so it is not in the span of the later rows.) -/
theorem tri_length_le_finrank_span (H : ι → Finset Q) (l : List (ι × Q))
    (h : Tri (fun i q => q ∈ H i) l) :
    l.length ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {v : Q → ZMod 2 | ∃ p ∈ l, v = indicator (H p.1)}) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p rest ih =>
    have h' : p.2 ∈ H p.1 ∧ (∀ p' ∈ rest, ¬ p.2 ∈ H p'.1) ∧ Tri (fun i q => q ∈ H i) rest := h
    obtain ⟨h1, h2, h3⟩ := h'
    have ih' := ih h3
    have hle : Submodule.span (ZMod 2) {v : Q → ZMod 2 | ∃ p' ∈ rest, v = indicator (H p'.1)}
        ≤ Submodule.span (ZMod 2)
          {v : Q → ZMod 2 | ∃ p' ∈ p :: rest, v = indicator (H p'.1)} := by
      apply Submodule.span_mono
      rintro v ⟨p', hp', hv⟩
      exact ⟨p', List.mem_cons_of_mem _ hp', hv⟩
    have hmem : indicator (H p.1) ∈ Submodule.span (ZMod 2)
        {v : Q → ZMod 2 | ∃ p' ∈ p :: rest, v = indicator (H p'.1)} :=
      Submodule.subset_span ⟨p, List.mem_cons_self, rfl⟩
    have hker : Submodule.span (ZMod 2) {v : Q → ZMod 2 | ∃ p' ∈ rest, v = indicator (H p'.1)}
        ≤ LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : Q => ZMod 2) p.2) := by
      apply Submodule.span_le.2
      rintro v ⟨p', hp', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
      unfold indicator
      exact ite_eq_right (h2 p' hp')
    have hnot : indicator (H p.1) ∉ Submodule.span (ZMod 2)
        {v : Q → ZMod 2 | ∃ p' ∈ rest, v = indicator (H p'.1)} := by
      intro hc
      have h4 := hker hc
      rw [LinearMap.mem_ker, LinearMap.proj_apply] at h4
      have h5 : indicator (H p.1) p.2 = 1 := by
        unfold indicator
        exact ite_eq_left h1
      rw [h5] at h4
      exact one_ne_zero h4
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne hle (fun heq => hnot (by rw [heq]; exact hmem)))
    rw [List.length_cons]
    omega

/-- A triangular list of `k` rows of `H` shows `rank H ≥ k`. -/
theorem tri_length_le_finrank (H : ι → Finset Q) (l : List (ι × Q))
    (h : Tri (fun i q => q ∈ H i) l) : l.length ≤ Module.finrank (ZMod 2) (rowSpace H) := by
  refine le_trans (tri_length_le_finrank_span H l h) (Submodule.finrank_mono ?_)
  unfold rowSpace
  apply Submodule.span_mono
  rintro v ⟨p, _, rfl⟩
  exact ⟨p.1, rfl⟩

end Triangular

/-- The index of the pair of axes `{i, a}` in `(01, 02, 03, 12, 13, 23)`, on numbers. -/
def prN (i a : Nat) : Nat :=
  (([[0, 0, 1, 2], [0, 0, 3, 4], [1, 3, 0, 5], [2, 4, 5, 0]] : List (List Nat)).getD i []).getD a 0

/-- The (row, pivot) pairs for the edges of direction `i`: for every vertex `x ≠ 0` whose
first nonzero coordinate is on an axis `a ≠ i`, the edge row `E(x, i)` (row `4·w(x) + i` of
`hx`) with pivot the face `(x, {i, a})`.  The vertices are listed in increasing
lexicographic order of `(−x₀, −x₁, −x₂, −x₃) mod 6`. -/
def famOfAxis (i : Nat) : List (Fin 5184 × Fin 7776) :=
  (List.range 1296).filterMap fun t =>
    let x0 := (6 - t / 216 % 6) % 6
    let x1 := (6 - t / 36 % 6) % 6
    let x2 := (6 - t / 6 % 6) % 6
    let x3 := (6 - t % 6) % 6
    let a := if x0 ≠ 0 then 0 else if x1 ≠ 0 then 1 else if x2 ≠ 0 then 2
      else if x3 ≠ 0 then 3 else 4
    if a = 4 ∨ a = i then none
    else some (⟨(4 * (x3 + 6 * (x2 + 6 * (x1 + 6 * x0))) + i) % 5184, Nat.mod_lt _ (by decide)⟩,
      ⟨(6 * (x0 + 6 * (x1 + 6 * (x2 + 6 * x3))) + prN i a) % 7776, Nat.mod_lt _ (by decide)⟩)

/-- 3885 rows of `hx` with their pivots (a discrete gradient pairing edges with faces). -/
@[irreducible] def famList : List (Fin 5184 × Fin 7776) :=
  famOfAxis 3 ++ famOfAxis 2 ++ famOfAxis 1 ++ famOfAxis 0

/-- **The family is triangular and has 3885 members** (`native_decide`). -/
theorem fam_ok :
    Tri (fun (i : Fin 5184) (q : Fin 7776) => q.val ∈ hxList i.val) famList ∧
      famList.length = 3885 := by
  native_decide

/-- The same in terms of the sets `hx4 i`. -/
theorem tri_hx4 : Tri (fun (i : Fin 5184) (q : Fin 7776) => q ∈ hx4 i) famList :=
  Tri.of_iff (fun i q => (mem_hx4 i q).symm) famList fam_ok.1

/-- **`rank hx ≥ 3885`** for the matrix `hx` of the file. -/
theorem rank_hx4_ge : 3885 ≤ Module.finrank (ZMod 2) (rowSpace hx4) :=
  le_of_eq_of_le fam_ok.2.symm (tri_length_le_finrank hx4 famList tri_hx4)

/-! ## 4. The dimension of the logical space -/

section Dimension

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- `k` functionals that vanish on the stabilizers and are dual to `k` zero-syndrome vectors
show `dim K ≥ dim S + k`.  (The companion of `mem_S_of_functionals_vanish`, which needs
equality.) -/
theorem finrank_S_add_le (C : Sector Q) {k : ℕ}
    (φ : Fin k → (Q → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hS : ∀ i, ∀ s ∈ C.S, φ i s = 0)
    (z : Fin k → Q → ZMod 2) (hz : ∀ j, z j ∈ C.K)
    (hpair : ∀ i j, φ i (z j) = if i = j then 1 else 0) :
    Module.finrank (ZMod 2) C.S + k ≤ Module.finrank (ZMod 2) C.K := by
  let Φ : C.K →ₗ[ZMod 2] (Fin k → ZMod 2) := LinearMap.pi fun i => (φ i).comp C.K.subtype
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨∑ j, y j • (⟨z j, hz j⟩ : C.K), ?_⟩
    funext i
    simp only [Φ, map_sum, map_smul, LinearMap.pi_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, smul_eq_mul, hpair]
    simp
  have hrange : Module.finrank (ZMod 2) (LinearMap.range Φ) = k := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top]
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  let S' : Submodule (ZMod 2) C.K := Submodule.comap C.K.subtype C.S
  have hS'le : S' ≤ LinearMap.ker Φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext i
    exact hS i _ hx
  have hS'dim : Module.finrank (ZMod 2) S' = Module.finrank (ZMod 2) C.S :=
    (Submodule.comapSubtypeEquivOfLe C.S_le_K).finrank_eq
  have hmono := Submodule.finrank_mono hS'le
  omega

end Dimension

section Model

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- `dim Z ≥ dim B + 6` for every period: the six slice parities and the six planes. -/
theorem toric_finrank_ge [Nontrivial R] :
    Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6
      ≤ Module.finrank (ZMod 2) (kerOf (Erow (R := R))) :=
  finrank_S_add_le (toricSector (R := R))
    (fun P => parityL (slice (lo P) (hi P) 0 0))
    (fun P _ hs => parityOn_slice_eq_zero_of_mem_rowSpace (lo_ne_hi P) 0 0 hs)
    (fun P => indicator (plane (lo P) (hi P)))
    (fun P => plane_mem_kerOf (lo_ne_hi P))
    (fun P Q => by
      show parityOn (slice (lo P) (hi P) 0 0) (indicator (plane (lo Q) (hi Q))) = _
      rw [parityOn_slice_plane (lo_ne_hi P) (lo_ne_hi Q), pr_lo_hi, pr_lo_hi])

/-- The duality exchanges edge rows and cube rows, so the two ranks are equal. -/
theorem finrank_Crow_eq_finrank_Erow :
    Module.finrank (ZMod 2) (rowSpace (Crow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Erow (R := R))) := by
  rw [← rowSpace_eq_of_range_eq (range_dual_Erow (R := R))]
  exact finrank_rowSpace_map (dual (R := R)) Erow

/-- **`dim Z = dim B + 6` from one rank lower bound.**  If the edge rows have rank at least
`r` and `6·|R|⁴ ≤ 2r + 6`, then `dim Z = 6|R|⁴ − rank E ≤ rank E + 6 = rank C + 6`, and the
reverse inequality is `toric_finrank_ge`. -/
theorem finrank_kerOf_eq_of_rank_ge [Nontrivial R] (r : ℕ)
    (hn : Fintype.card R ^ 4 * 6 ≤ 2 * r + 6)
    (hr : r ≤ Module.finrank (ZMod 2) (rowSpace (Erow (R := R)))) :
    Module.finrank (ZMod 2) (kerOf (Erow (R := R)))
      = Module.finrank (ZMod 2) (rowSpace (Crow (R := R))) + 6 := by
  have h1 := finrank_kerOf_add_finrank_rowSpace (Erow (R := R))
  rw [card_face] at h1
  have h2 := toric_finrank_ge (R := R)
  have h3 := finrank_Crow_eq_finrank_Erow (R := R)
  omega

end Model

local instance fact6 : Fact (1 < 6) := ⟨by norm_num⟩

theorem hgen6 : ∀ s : ZMod 6, ∃ n : ℕ, (n : ZMod 6) = s :=
  fun s => ⟨s.val, ZMod.natCast_zmod_val s⟩

/-- The edge rows of the 6-periodic model have rank at least 3885: their rank is the rank of
the file's `hx`. -/
theorem rank_Erow_ge : 3885 ≤ Module.finrank (ZMod 2) (rowSpace (Erow (R := ZMod 6))) := by
  rw [← finrank_rowSpace_map encN (Erow (R := ZMod 6)), ← rowSpace_eq_of_range_eq range_hx4]
  exact rank_hx4_ge

/-- **`dim Z = dim B + 6` for `L = 6`** (the hypothesis `hdim` of `Code04.lean`). -/
theorem hdim6 : Module.finrank (ZMod 2) (kerOf (Erow (R := ZMod 6)))
    = Module.finrank (ZMod 2) (rowSpace (Crow (R := ZMod 6))) + 6 :=
  finrank_kerOf_eq_of_rank_ge 3885 (by rw [ZMod.card]; norm_num) rank_Erow_ge

/-- The rank of the 5184 edge rows is exactly 3885 (was `Code04_Open.rank_edge_rows`). -/
theorem rank_edge_rows :
    Module.finrank (ZMod 2) (rowSpace (Erow (R := ZMod 6))) = 3885 := by
  have h1 := finrank_kerOf_add_finrank_rowSpace (Erow (R := ZMod 6))
  rw [card_face, ZMod.card] at h1
  have h2 := hdim6
  have h3 := finrank_Crow_eq_finrank_Erow (R := ZMod 6)
  omega

/-- The rank of the 5184 cube rows is exactly 3885 (was `Code04_Open.rank_cube_rows`). -/
theorem rank_cube_rows :
    Module.finrank (ZMod 2) (rowSpace (Crow (R := ZMod 6))) = 3885 := by
  rw [finrank_Crow_eq_finrank_Erow]
  exact rank_edge_rows

/-- Every X-check of the file acts on exactly six qubits. -/
theorem card_hx4 (i : Fin 5184) : (hx4 i).card = 6 := by
  have h : hx4 i = (Erow (R := ZMod 6) (vtx (i.val / 4), axisOf i.val)).map encN.toEmbedding :=
    row_eq_map (match_hx.1 i)
  rw [h, Finset.card_map]
  exact card_E _ _

/-- Every Z-check of the file acts on exactly six qubits. -/
theorem card_hz4 (i : Fin 5184) : (hz4 i).card = 6 := by
  have h : hz4 i
      = (Crow (R := ZMod 6) (vtx (i.val / 4), axisOf (3 - i.val % 4))).map encN.toEmbedding :=
    row_eq_map (match_hz.1 i)
  rw [h, Finset.card_map]
  exact card_C _ _

/-- The matrix `hx` of the file has rank 3885. -/
theorem rank_hx4 : Module.finrank (ZMod 2) (rowSpace hx4) = 3885 := by
  rw [rowSpace_eq_of_range_eq range_hx4, finrank_rowSpace_map encN (Erow (R := ZMod 6))]
  exact rank_edge_rows

/-- The matrix `hz` of the file has rank 3885. -/
theorem rank_hz4 : Module.finrank (ZMod 2) (rowSpace hz4) = 3885 := by
  rw [rowSpace_eq_of_range_eq range_hz4, finrank_rowSpace_map encN (Crow (R := ZMod 6))]
  exact rank_cube_rows

/-! ## 5. The certificate -/

/-- `hx · hzᵀ = 0` for the file. -/
theorem comm4 (i k : Fin 5184) : parityOn (hx4 i) (indicator (hz4 k)) = 0 :=
  modelZ.comm i k

/-- `hz · hxᵀ = 0` for the file. -/
theorem comm4' (k i : Fin 5184) : parityOn (hz4 k) (indicator (hx4 i)) = 0 := by
  rw [parityOn_indicator_comm]
  exact comm4 i k

/-- **Every Z-type logical operator of code4 has weight at least 36.** -/
theorem code4_dZ_ge : ∀ v, (Sector.ofChecks hx4 hz4 comm4).IsLogical v → 36 ≤ wt v := by
  intro v hv
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  have h := modelZ.le_wt hgen6 hdim6 v hv.1 hv.2
  rw [hcard] at h
  exact h

/-- **Every X-type logical operator of code4 has weight at least 36.** -/
theorem code4_dX_ge : ∀ v, (Sector.ofChecks hz4 hx4 comm4').IsLogical v → 36 ≤ wt v := by
  intro v hv
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  have h := (lower_bound_both_sectors encN (dualN 6) hx4 hz4 modelZ modelX hgen6 hdim6).2
    v hv.1 hv.2
  rw [hcard] at h
  exact h

/-- **Six logical qubits**: for the file, `dim K = dim S + 6` (`7776 − 3885 = 3885 + 6`). -/
theorem code4_k : Module.finrank (ZMod 2) (kerOf hx4)
    = Module.finrank (ZMod 2) (rowSpace hz4) + 6 := by
  have h := finrank_kerOf_add_finrank_rowSpace hx4
  rw [rank_hx4, Fintype.card_fin] at h
  rw [rank_hz4]
  exact Nat.add_right_cancel (h.trans (by norm_num))

/-- The agent's witness: the field `"witness_support"` of `code4_answer.json`. -/
@[irreducible] def witnessList : List Nat := parseNatList answerText "witness_support"

/-- The agent's witness as a set of qubits. -/
def witness4 : Finset (Fin 7776) := univ.filter fun q => q.val ∈ witnessList

/-- **The agent's witness is the coordinate plane `Π₀₁`** (`native_decide`); the answer
file has 831 bytes, declares sector Z and lists 36 distinct qubit numbers below 7776. -/
theorem match_witness :
    answerText.utf8ByteSize = 831 ∧
      parseStr answerText "witness_sector" = some "Z" ∧ witnessList.length = 36 ∧
      witnessList.Nodup ∧ (∀ k ∈ witnessList, k < 7776) ∧
      witnessList.toFinset = (plane (R := ZMod 6) 0 1).image (fnum 6) := by
  native_decide

/-- **The agent's witness is a Z-type logical operator of weight 36.** -/
theorem code4_witness :
    (Sector.ofChecks hx4 hz4 comm4).IsLogical (indicator witness4) ∧
      wt (indicator witness4) = 36 := by
  have hw : indicator witness4 = relabel encN (indicator (plane (R := ZMod 6) 0 1)) := by
    rw [relabel_indicator]
    exact congrArg indicator (row_eq_map match_witness.2.2.2.2.2)
  obtain ⟨h1, h2, h3⟩ := plane_isLogical (R := ZMod 6) (a := 0) (b := 1) (by decide)
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  rw [hw]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show relabel encN (indicator (plane (R := ZMod 6) 0 1)) ∈ kerOf hx4
    rw [modelZ.mem_kerOf, relabel_symm_relabel]
    exact h1
  · show relabel encN (indicator (plane (R := ZMod 6) 0 1)) ∉ rowSpace hz4
    rw [modelZ.mem_rowSpace, relabel_symm_relabel]
    exact h2
  · rw [wt_relabel, h3, hcard]
    norm_num

/-- **The bound is attained**: a Z-type logical operator of weight 36 exists. -/
theorem code4_attained :
    ∃ v, (Sector.ofChecks hx4 hz4 comm4).IsLogical v ∧ wt v = 36 :=
  ⟨indicator witness4, code4_witness⟩

/-- An X-type logical operator of weight 36 exists as well. -/
theorem code4_attained_X :
    ∃ v, (Sector.ofChecks hz4 hx4 comm4').IsLogical v ∧ wt v = 36 := by
  obtain ⟨v, h1, h2, h3⟩ :=
    (upper_bound_both_sectors encN (dualN 6) hx4 hz4 modelZ modelX).2
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  rw [hcard] at h3
  exact ⟨v, ⟨h1, h2⟩, h3⟩

/-- **code4: d = 36.**  Both lower bounds and both attainments in one statement. -/
theorem code4_distance :
    (∀ v, (Sector.ofChecks hx4 hz4 comm4).IsLogical v → 36 ≤ wt v) ∧
      (∀ v, (Sector.ofChecks hz4 hx4 comm4').IsLogical v → 36 ≤ wt v) ∧
      (∃ v, (Sector.ofChecks hx4 hz4 comm4).IsLogical v ∧ wt v = 36) ∧
      (∃ v, (Sector.ofChecks hz4 hx4 comm4').IsLogical v ∧ wt v = 36) :=
  ⟨code4_dZ_ge, code4_dX_ge, code4_attained, code4_attained_X⟩

end QEDVerify.Cert04

/-! ## Axiom audit

Each list must consist of `propext`, `Classical.choice`, `Quot.sound` and axioms named
`QEDVerify.Cert04.<theorem>._native.native_decide.ax_1_1` for the five theorems listed in
the header; never `sorryAx`. -/

#print axioms QEDVerify.Cert04.code4_dZ_ge
#print axioms QEDVerify.Cert04.code4_dX_ge
#print axioms QEDVerify.Cert04.code4_attained
#print axioms QEDVerify.Cert04.code4_witness
#print axioms QEDVerify.Cert04.code4_attained_X
#print axioms QEDVerify.Cert04.code4_distance
#print axioms QEDVerify.Cert04.code4_k
#print axioms QEDVerify.Cert04.file_wellformed
#print axioms QEDVerify.Cert04.modelZ
#print axioms QEDVerify.Cert04.modelX
#print axioms QEDVerify.Cert04.rank_hx4_ge
#print axioms QEDVerify.Cert04.hdim6
#print axioms QEDVerify.Cert04.rank_edge_rows
#print axioms QEDVerify.Cert04.rank_cube_rows
#print axioms QEDVerify.Cert04.rank_hx4
#print axioms QEDVerify.Cert04.rank_hz4
#print axioms QEDVerify.Cert04.comm4
#print axioms QEDVerify.Cert04.tri_length_le_finrank
#print axioms QEDVerify.Cert04.toric_finrank_ge
