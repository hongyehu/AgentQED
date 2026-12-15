/-
Implementation details outside the Lean proofs for code8 and code9.

The formalized rules are proved in `Code08.lean`.
See `verification/rules/BY_CODE.md` for the rule labels. The following claims about
programs and data would require additional models of the implementations.

* C8-R6 (b), C8-R12, C8-R19 (C9-R6, C9-R12, C9-R18) — that the loops `Linear::build`,
  `Linear::solve` and the pivot construction at `8S:317–325` perform Gaussian elimination
  correctly (return a kernel basis, a particular solution, an echelon basis of the row
  space).  `Code08.lean` proves the mathematics around them: the solution set is
  `a₀ + ker` (`affine_solutions`), a span over GF(2) is the set of subset sums
  (`mem_span_range_iff_subset_sum`), a word that reduces to zero is in the span
  (`mem_of_reduces_to_zero`), an echelon family has the leading-position property
  (`exists_top_of_subset_sum`).
* C8-R9 (C9-R9) — the bookkeeping of targets and known masks in `accept`.  Its
  mathematical content is the cell decomposition C8-R1 (`mem_kerOf_iff_cells`).
* C8-R11 (C9-R11) — the three-edge dictionary: a table of all subsets of size ≤ 3 with
  exact key comparison.  It enters `listing_complete` as the hypothesis that a shortcut
  returns every solution of its call.
* C8-R16 (C9-R15) — that `product` and `reflected` in `filters.hpp` compute, on 64-bit
  words, the ordinary carry-less product folded once and the bit reversal.
  `conv_eq_fold` and `refl_neg_one_val` prove that these two operations ARE the cyclic
  product and the reversal used in the invariance proof; the machine semantics is not
  formalized.
* Section 3.3 of the catalogue (L19) — `search_reaches_target` proves the induction along
  the search for a model of `search` / `accept` / `choices`; its hypotheses about the
  target word are the local rules, and the step from the rules to those hypotheses for the
  concrete programs was not formalized.
-/
import QEDVerify

namespace QEDVerify.Code08Open

end QEDVerify.Code08Open
