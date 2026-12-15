/-
Adapted for `check07g` (code25) from `Check07Base.lean`: namespace
`QEDVerify.Check07.G`, `checkInput` -> `checkInputG` (`Check07GDef.lean`), `check07_` -> `check07g_`;
the field `evenSrc` of `InputOK` replaces `cover`.
The text below is otherwise that of `Check07Base.lean`.
-/
/-
Soundness of the verified checker `check07` (column degree `deg ≥ 3`) — shared definitions.
Ported from `Check06Base.lean`; the differences are in `InputOK` (the column degree is
`(mkCtx f sec).deg` instead of 3, and the covering class `coverSet`).

The checker (`Check07Def.lean`) works with qubit numbers (`ℕ`) and lists; the rule lemmas
(`Code06.lean`) with `Fin n` and finite sets.  This file fixes the dictionary and the three
interfaces between the parts of the soundness proof:

* `InputOK f sec` — what `checkInputG` establishes (`Check07Input.lean`);
* `Target … root v` — the operators that the growth phase from the root polygon `root` has to
  exclude;
* `JobDone … P job` — every closed polygon that the runs of a job are bound to visit has the
  property `P` (`Check07Enum.lean` proves `roots_complete`).
-/
import QEDVerify.Check07GDef
import QEDVerify.Code06

namespace QEDVerify.Check07.G

open Finset QEDVerify QEDVerify.Code06

/-- The set of qubits `q : Fin N` whose number occurs in `l`. -/
def rowSet (N : ℕ) (l : List ℕ) : Finset (Fin N) := Finset.univ.filter fun q => q.val ∈ l

@[simp] theorem mem_rowSet {N : ℕ} {l : List ℕ} {q : Fin N} : q ∈ rowSet N l ↔ q.val ∈ l := by
  simp [rowSet]

/-- The rows of a list of rows, as sets of qubits indexed by the position in the list. -/
def rowsOf (N : ℕ) (L : List (List ℕ)) : Fin L.length → Finset (Fin N) := fun i => rowSet N (L.get i)

/-- Syndrome rows of the sector as sets. -/
def rowsC (f : CodeFile) (sec : Sec) : Fin (checks f sec).length → Finset (Fin f.n) :=
  rowsOf f.n (checks f sec)

/-- Stabilizer generators of the sector as sets. -/
def rowsS (f : CodeFile) (sec : Sec) : Fin (stabs f sec).length → Finset (Fin f.n) :=
  rowsOf f.n (stabs f sec)

/-- The first half of the qubits (the block whose weight breaks ties). -/
def halfSet (f : CodeFile) : Finset (Fin f.n) := Finset.univ.filter fun q => q.val < f.n / 2

/-- The covering class: the first `(number of checks) / deg` syndrome rows (`coverOK` tests that
they contain every qubit exactly once). -/
def coverSet (f : CodeFile) (sec : Sec) : Finset (Fin (checks f sec).length) :=
  Finset.univ.filter fun i => i.val < (checks f sec).length / (mkCtx f sec).deg

/-! ### The static tables of `mkCtx` -/

@[simp] theorem mkCtx_n (f : CodeFile) (sec : Sec) : (mkCtx f sec).n = f.n := rfl

@[simp] theorem mkCtx_half (f : CodeFile) (sec : Sec) : (mkCtx f sec).half = f.n / 2 := rfl

@[simp] theorem mkCtx_rows_size (f : CodeFile) (sec : Sec) :
    (mkCtx f sec).rows.size = (checks f sec).length := by
  simp [mkCtx]

@[simp] theorem mkCtx_stab_size (f : CodeFile) (sec : Sec) :
    (mkCtx f sec).stab.size = (stabs f sec).length := by
  simp [mkCtx]

theorem mkCtx_row (f : CodeFile) (sec : Sec) (c : ℕ) :
    (mkCtx f sec).row c = (checks f sec).getD c [] := by
  simp [mkCtx, Ctx.row]

theorem mkCtx_stabRow (f : CodeFile) (sec : Sec) (i : ℕ) :
    (mkCtx f sec).stabRow i = (stabs f sec).getD i [] := by
  simp [mkCtx, Ctx.stabRow]

theorem mkCtx_row_fin (f : CodeFile) (sec : Sec) (c : Fin (checks f sec).length) :
    (mkCtx f sec).row c.val = (checks f sec).get c := by
  rw [mkCtx_row]
  simp [List.getD_eq_getElem?_getD]

theorem mkCtx_stabRow_fin (f : CodeFile) (sec : Sec) (i : Fin (stabs f sec).length) :
    (mkCtx f sec).stabRow i.val = (stabs f sec).get i := by
  rw [mkCtx_stabRow]
  simp [List.getD_eq_getElem?_getD]

theorem mem_rowsC {f : CodeFile} {sec : Sec} {c : Fin (checks f sec).length} {q : Fin f.n} :
    q ∈ rowsC f sec c ↔ q.val ∈ (mkCtx f sec).row c.val := by
  rw [mkCtx_row_fin]
  simp [rowsC, rowsOf]

theorem mem_rowsS {f : CodeFile} {sec : Sec} {i : Fin (stabs f sec).length} {q : Fin f.n} :
    q ∈ rowsS f sec i ↔ q.val ∈ (mkCtx f sec).stabRow i.val := by
  rw [mkCtx_stabRow_fin]
  simp [rowsS, rowsOf]

/-! ### What `checkInputG` establishes -/

/-- The facts about the input that the rules use.  `Check07Input.lean` proves
`checkInputG f sec = true → InputOK f sec`. -/
structure InputOK (f : CodeFile) (sec : Sec) : Prop where
  /-- the fibre length is positive and divides `n` and `n / 2` -/
  m_pos : 0 < (mkCtx f sec).m
  m_dvd : (mkCtx f sec).m ∣ f.n
  m_dvd_half : (mkCtx f sec).m ∣ f.n / 2
  /-- rows: entries in range, no repeated entry, at least two entries in a check -/
  row_lt : ∀ r ∈ checks f sec, ∀ q ∈ r, q < f.n
  row_nodup : ∀ r ∈ checks f sec, r.Nodup
  row_two : ∀ r ∈ checks f sec, 2 ≤ r.length
  stab_lt : ∀ r ∈ stabs f sec, ∀ q ∈ r, q < f.n
  stab_nodup : ∀ r ∈ stabs f sec, r.Nodup
  /-- the column table: `deg` different checks through every qubit, and exactly those -/
  col_nodup : ∀ q, q < f.n → ((mkCtx f sec).colOf q).Nodup
  col_len : ∀ q, q < f.n → ((mkCtx f sec).colOf q).length = (mkCtx f sec).deg
  col_iff : ∀ q, q < f.n → ∀ c,
    c ∈ (mkCtx f sec).colOf q ↔ c < (checks f sec).length ∧ q ∈ (mkCtx f sec).row c
  /-- the column degree is at least three, and every qubit lies on exactly `deg` checks -/
  deg_ge : 3 ≤ (mkCtx f sec).deg
  degq : ∀ q : Fin f.n, (Finset.univ.filter fun i => q ∈ rowsC f sec i).card = (mkCtx f sec).deg
  /-- every undetectable support has even weight, for one of two reasons: every qubit lies on
  exactly one check of the covering class, or the column degree is odd -/
  evenSrc : (∀ q : Fin f.n, ∃! i, i ∈ coverSet f sec ∧ q ∈ rowsC f sec i) ∨ Odd (mkCtx f sec).deg
  /-- two different checks share at most one qubit -/
  squareFree : SquareFree (rowsC f sec)
  /-- checks and stabilizer rows commute -/
  comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0
  /-- the fibre shift and its inverse map checks to checks and stabilizer rows to stabilizer rows -/
  shiftC : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec,
    ∀ x, x ∈ r' ↔ x ∈ r.map (shiftQ (mkCtx f sec).m)
  unshiftC : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec,
    ∀ x, x ∈ r' ↔ x ∈ r.map (unshiftQ (mkCtx f sec).m)
  shiftS : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec,
    ∀ x, x ∈ r' ↔ x ∈ r.map (shiftQ (mkCtx f sec).m)
  unshiftS : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec,
    ∀ x, x ∈ r' ↔ x ∈ r.map (unshiftQ (mkCtx f sec).m)

/-- The sector searched. -/
noncomputable def sectorOf (f : CodeFile) (sec : Sec)
    (comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0) : Sector (Fin f.n) :=
  Sector.ofChecks (rowsC f sec) (rowsS f sec) comm

/-! ### The operators the growth phase has to exclude -/

/-- `Target … W root v`: `v` is a logical operator of least cost (weight, then weight on the first
half) of weight at most `W` that contains the qubits of `root` and in whose support no Tanner
polygon has fewer qubits than `root`. -/
def Target (f : CodeFile) (sec : Sec)
    (comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0) (W : ℕ)
    (root : List ℕ) (v : Fin f.n → ZMod 2) : Prop :=
  (sectorOf f sec comm).IsCostMin (Sector.lexCost (Sector.blockWt (halfSet f))) v ∧
  wt v ≤ W ∧
  (∀ x ∈ root, ∃ h : x < f.n, v ⟨x, h⟩ ≠ 0) ∧
  ∀ (x : Fin f.n ⊕ Fin (checks f sec).length) (c : (tanner (rowsC f sec) (supp v)).Walk x x),
    c.IsCycle → 2 * root.length ≤ c.length

/-! ### Jobs -/

/-- `runJob` for an arbitrary visit function. -/
def runJobG {U : Type} (vis : List ℕ → U → Bool × U) (cx : Ctx) (gmax : ℕ) : Job → U → Bool × U
  | .poly p, u => vis p u
  | .st root path last, u =>
    dfs vis cx (distTable cx root) gmax root (gmax - 1 - path.length) path last u

theorem runJob_eq {U : Type} (orc : Oracle U) (cx : Ctx) (W gmax : ℕ) (z0 : St) (u0 : U)
    (E R r : ℕ) (job : Job) (u : U) :
    runJob orc cx W gmax z0 u0 E R r job u = runJobG (visit orc cx W z0 u0 E R r) cx gmax job u := by
  cases job <;> rfl

/-- `JobDone cx gmax P job`: the property `P` holds for every closed polygon `p` (most recent
qubit first) that every successful run of the job, whatever its visit function, has visited
successfully. -/
def JobDone (cx : Ctx) (gmax : ℕ) (P : List ℕ → Prop) (job : Job) : Prop :=
  ∀ p : List ℕ,
    (∀ (U : Type) (vis : List ℕ → U → Bool × U) (u : U),
      (runJobG vis cx gmax job u).1 = true → ∃ u', (vis p u').1 = true) → P p

end QEDVerify.Check07.G
