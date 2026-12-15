/-
Soundness of the verified checker `check23` (DPLL search after the reference engine
`solver/aitools/src/qd_exact.cpp`; code23).

## What is proved

`check23_sound`: let `f` be a parsed input file (`n`, the rows `hx`, the rows `hz`), `W` a cutoff
and `sec` a sector.  If

* `checkInput f sec = true` (the rows of `hx` and `hz` have no repeated entry, lie in the range
  and commute; the column table of the sector lists every row of every qubit, with at most
  `maxcol` rows per qubit), and
* `checkJob f W sec j = true` for every job `j < numJobs f W sec`,

then sector `sec` of the CSS code of `f` has no nontrivial logical operator of weight `≤ W`:

  `∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) _).IsLogical v → W < wt v`.

For `sec = Sec.Z` the checks are the rows of `hx` and the stabilizers the rows of `hz`; for
`sec = Sec.X` the roles are exchanged.  `rowsC f sec i` is row `i` as a set of qubits `Fin f.n`;
`Sector.ofChecks`, `IsLogical`, `wt` are those of `Basic.lean`.  The commutation proof that
`Sector.ofChecks` needs is `check23_comm`, derived from `checkInput`.

## The argument

Let `v` be a logical of weight `≤ W`; take a logical `U` of least weight (`exists_isCostMin`) and
its support `Us`, `r` its smallest qubit.  Job `r · 2^splitD + x` starts at root `r` (qubits `< r`
OUT, `r` IN: consistent with `Us`, `inv_initSt`) and follows the branch decisions given by the
bits of `x`; every decision sequence of length `splitD` is some `x` (`bitsOf_surj`).  Along the
branch that agrees with `Us`:

* propagation keeps the state consistent and reports no conflict (`prop_sound`, row rules in
  `Check23Inv`);
* no bound prunes it (`bound_sound`: weight, count of odd rows with the column bound, packing);
* the branch qubit goes IN if it lies in `Us`, OUT otherwise, and the job explores that child
  (`search_sound`);
* a leaf accepted by `leafOK` would be a nonzero certified stabilizer inside `supp U`, which the
  closed-subset rule `IsMinLogical.eq_zero_or_eq_of_supp_subset` excludes (`leaf_sound`);
* running out of fuel returns `false`.

So that job returns `false` — contradiction.  No hint (bookkeeping, branching row, packing
order, stabilizer certificate) is trusted: each action is re-verified on the state.

## What is trusted

The Lean kernel, the definitions of `Basic.lean`, the three standard axioms, and — for the
passage from this theorem to a statement about a file — the Lean compiler and runtime that
evaluate `checkInput` and `checkJob` natively, including Lean's JSON parser.
-/
import QEDVerify.Check23Leaf

namespace QEDVerify.Check23

open QEDVerify

/-- **Soundness of the checker.**  If the input test of sector `sec` and every job of the sector
at cutoff `W` return `true`, the sector has no nontrivial logical operator of weight `≤ W`. -/
theorem check23_sound (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (check23_comm hin)).IsLogical v →
      W < wt v := by
  intro v hv
  by_contra hle
  have hle' : wt v ≤ W := Nat.le_of_not_lt hle
  obtain ⟨U, hU⟩ := Sector.exists_isCostMin
    (C := Sector.ofChecks (rowsC f sec) (rowsS f sec) (check23_comm hin)) wt ⟨v, hv⟩
  have hmin : (Sector.ofChecks (rowsC f sec) (rowsS f sec) (check23_comm hin)).IsMinLogical U :=
    ⟨hU.1, hU.2⟩
  have hUW : wt U ≤ W := le_trans (hU.2 v hv) hle'
  have hcard : ((supp U).map Fin.valEmbedding).card = wt U := Finset.card_map _
  have hne : ((supp U).map Fin.valEmbedding).Nonempty := by
    apply Finset.Nonempty.map
    by_contra h0
    exact hU.1.ne_zero (eq_zero_of_supp_eq_empty (Finset.not_nonempty_iff_eq_empty.1 h0))
  have hlt : ∀ q ∈ (supp U).map Fin.valEmbedding, q < (mkTab f sec).n := by
    intro q hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hq
    exact a.isLt
  obtain ⟨hcomm, hcols⟩ := and_true' hin
  exact jobs_sound (D := splitD) (good_of hcomm hmin.1.1) (goodCols_of hcols) (by omega) hne hlt
    (fun st w hI hl => leaf_sound hcomm hmin st w hI hl) (fun j hj => hjobs j hj)

/-- The same as an exclusion statement (`Sector.Excluded`). -/
theorem check23_excluded (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    (Sector.ofChecks (rowsC f sec) (rowsS f sec) (check23_comm hin)).Excluded W :=
  check23_sound f W sec hin hjobs

end QEDVerify.Check23

/-! ## Axiom audit -/

#print axioms QEDVerify.Check23.check23_comm
#print axioms QEDVerify.Check23.check23_sound
#print axioms QEDVerify.Check23.check23_excluded
