/-
Implementation details outside the Lean proofs for code1 and code2.

The formalized rules are proved in `Code01.lean`.
See `verification/rules/BY_CODE.md` for the rule labels. The following claims about
programs and data would require additional models of the implementations.

  * C1-R15  `Path::rec` enumerates every simple cycle through the start edge
            (`fast.cpp:207–236`);
  * C1-R23  the BFS at `fast.cpp:55–64` produces a table with `hops t = 0` that changes by at
            most one along every edge;
  * C1-R24 (a)  the loop `calc` (`fast.cpp:178–205`) ends with a table satisfying the three
            properties assumed by `Code01.cost_le_walkCost`;
  * C1-R5   the insertion and reduction loops (`fast.cpp:66–74`, `:79–92`) keep the
            invariants assumed by `Code01.candidate_correct` and terminate;
  * C1-R19  the bit masks `maskU`, `maskV` (`fast.cpp:48–54`, `:254–255`) compute the
            relation `Code01.IsIsolated`;
  * section 3, case B: one theorem saying that a model of `Cycles::sub` reaches the tracked
            logical (the analogue of `Code01.completeness_two_slices`).  Its ingredients are
            proved: the start configuration (`exists_representative`), the chain to follow
            (`cycle_chain_exists`), and for each prune a lemma that it does not cut the
            chain (C1-R17 – R24).
-/
import QEDVerify

namespace QEDVerify.Code01Open

end QEDVerify.Code01Open
