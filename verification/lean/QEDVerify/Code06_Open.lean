/-
Implementation details outside the Lean proofs for code6 and code10.

The formalized rules are proved in `Code06.lean`.
See `verification/rules/BY_CODE.md` for the rule labels. The following claims about
programs and data would require additional models of the implementations.

* C6-R12 / C10-R11, model versus program.  `Code06.lean` proves that a *model* of the
  recursion `polygons` (`Reach`, `Emitted`) records every chordless polygon
  (`polygon_emitted`, `polygon_emitted_of_fibre`) and that this yields a root in every orbit
  (`roots_complete_of_model`).  Not proved: that `cycles.cpp:90-113` / `search.cpp:268-296`
  behave like the model; that the breadth-first tables (`cycles.cpp:123-124`,
  `search.cpp:319-323`) are distance tables; that `canonical` (`cycles.cpp:78-88`) returns a
  translate of its argument.
* C10-R11 (ii).  That `Enumerator::canonical()` (`search.cpp:251-267`) returns true on the
  lexicographically least name of an orbit.  Only the existence of a least name is proved
  (`exists_least_name`); the function itself is not modelled.
* C6-R3 / C10-R3.  That `init` (`cycles.cpp:31-39`, `search.cpp:28-36`) leaves in `echelon`
  vectors with pairwise different lowest coordinates that span the generator rows, and that
  the scan of `nontrivial` keeps the coordinates below the scan position zero.  The
  mathematics of the test is proved (`lowest_coord_mem_pivots`, `rowspace_test`).
* C6-R15 / C10-R14, bookkeeping.  That `members`, `adj` and `zone` compute the walks of the
  qubit graph on the selected set (`hasPolygon_of_new_qubit` takes such a walk as input).
* C6-R6 / C10-R5, bookkeeping.  That `blockRule`, `change` and `ban` implement the test of
  `eq_zero_of_forbidden`.
* C6-R16, C6-R17 / C10-R15, C10-R16, bookkeeping.  That `dirty`, `allocate` and `clean`
  maintain the invariant `Packed` and build a tree satisfying `Clean`; that the limits and
  the `fail` cache only abandon cuts.
* Section 3 of the catalogue, step 7 (induction along the growth phase).  One theorem
  saying that a model of `grow` reaches the tracked logical is not stated.  Its ingredients
  are proved: the object that is followed (`exists_lexMin_rooted`) and, for every prune, a
  lemma that it does not remove this object.
-/
import QEDVerify

namespace QEDVerify.Code06.Open

end QEDVerify.Code06.Open
