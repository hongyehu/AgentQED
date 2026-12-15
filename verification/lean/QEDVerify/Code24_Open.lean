/-
Implementation details outside the Lean proofs for code21, code22 and code24.

The formalized rules are proved in `Code21.lean`, `Code22.lean` and `Code24.lean`.
See `verification/rules/BY_CODE.md` for the rule labels. The following claims about
programs and data would require additional models of the implementations.

* C24-R13, model versus program.  `Code24.roots_complete_orbit_min` is an instance of the
  shared model of the root recursion (`Code06.Reach`, `Code06.Emitted`).  Not proved: that
  `fast.cpp:180-203` behaves like the model, that the truncated tables of `fast.cpp:292-297`
  are lower bounds for distances, and that the orientation test of line 191 is applied to the
  traversal (the mathematics of the test is `Code24.isPolygon_reverse`,
  `Code24.exists_oriented`).
* C24, section A.3, growth phase.  One theorem saying that a model of the growth reaches the
  tracked logical is not stated; for every prune there is a lemma that it does not remove the
  tracked logical.
* C22-R18, enumeration versus trees.  `Code22.priced_spoke_trees` takes as hypothesis that
  `m i` is at most the price of every injective `R`-tree of the target below spoke `i`.  Not
  proved: that the AND-OR structure built by `moore.hpp:19-30` contains every such tree and
  that `dp` computes a lower bound of the minimum over it; that the price transfers of
  `moore.hpp:76-82` keep `Σ_i price[x][i] ≤ UNIT`.
* C22-R13, R14, R17, bookkeeping.  That `localMinimum` and `pathImproves`
  (`search.cpp:178-246`) compute `P + g`, its weight, first-half weight, priority, and
  whether it contains a polygon (the union-find of lines 207-216).
* C22-R15, bookkeeping.  That the mirror trees replay `add`/`undo` exactly.
* C21-R5, C21-R8.  That the 89 labels are distinct, that the 2048 characters are distinct, and
  that the list of 7,843 planes of `flats.dat` meets every orbit of planes under the shift:
  finite computations on data that are not in Lean (asserted at `flats.py:8`, `:11`, `:24`,
  `flat_geometry.py:18`).
* C21-R9 (a), the tables.  That the six cover tables of the ledger pass the test of
  `Code21.cover_of_verifier` (a computation on files that are partly not archived), and that
  the bit operations of `verify_fast.cpp:27-37` perform that test.
* C21-R10.  That the loop of `fused.cpp:142-163` produces maps `ρ`, `repr` with the two
  identities assumed by `Code21.rho_eq_zero_iff`, `Code21.exact_matching`.
* C21-R11, joins.  That `scan` and the loops of styles 6, 10, 11, 12 visit every tuple of
  outside events of the prescribed shape whose signatures sum to zero.
* C21-R16.  The ledger assembly of `cover_audit.py`.
-/
import QEDVerify

namespace QEDVerify.Code24Open

end QEDVerify.Code24Open
