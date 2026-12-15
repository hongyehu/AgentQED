/-
Audit: prints, for every headline theorem, the axioms its proof depends on.
The expected output is only Lean's three standard axioms (propext, Classical.choice,
Quot.sound).  `sorryAx` in the list would mean an unfinished proof.
Run `lake env lean QEDVerify/Audit.lean` from `verification/lean/`.
-/
import QEDVerify

open QEDVerify QEDVerify.Sector QEDVerify.Product

#print axioms IsMinLogical.eq_zero_or_eq_of_supp_subset
#print axioms IsMinLogical.two_mul_inter_le
#print axioms exists_isCostMin
#print axioms IsCostMin.le_add_stab
#print axioms IsCostMin.isMinLogical
#print axioms IsCostMin.secondary_le_of_tie
#print axioms IsCostMin.block_tie
#print axioms exists_new_qubit_of_odd_check
#print axioms exists_first_candidate
#print axioms card_add_card_le_wt_of_disjoint_odd_cuts
#print axioms even_wt_of_ones_check
#print axioms Excluded.succ_of_even
#print axioms blockWt_permute
#print axioms IsCostMin.permute
#print axioms exists_isCostMin_normalized
#print axioms exists_lexMin_normalized
#print axioms Excluded.of_exchange
#print axioms card_le_wt_of_odd_on_disjoint
#print axioms card_le_wt_of_fibres
#print axioms mem_S_of_functionals_vanish
#print axioms exists_genInv
#print axioms exists_stabilizer_of_projections_vanish
#print axioms min_le_weight_of_logical
