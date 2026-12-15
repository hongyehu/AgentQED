/-
Implementation details outside the Lean proofs for code11, code12 and code13.

The formalized rules are proved in `Code11.lean`.
See `verification/rules/BY_CODE.md` for the rule labels. The following claims about
programs and data would require additional models of the implementations.

* C11-R9 — that the designs written by `covering.py` (`11D:14–54`) into the file `cover44`
  are covers and that the file holds a plan for every rotation-least count tuple.  These
  are the hypotheses `Plan.Valid` and `hplans` of `Code11.product_cover` /
  `Code11.plans_of_rotation_least`.  They are properties of a 29,970-byte table; the right
  tool is a computation (`audit_design.py` does it; a checker should repeat it).
* C12-R20, hypothesis (H9) — that the 31 generating masks of `bank31.dat` are linearly
  independent.  `Code12.cyclic_summands_independent` and `Code12.summand_hypotheses` prove
  the general statement (pairwise coprime divisors of a squarefree `x^M + 1` give
  independent summands); that the five polynomials of the bank are pairwise coprime
  divisors of `x^91 + 1`, and that the file contains the masks of exactly these
  polynomials, is a fact about the table which no program checks.
* C13-R19 (b) — that the Reed–Solomon selector space has dimension `> W`.  The program
  computes the rank and asserts it (`13S:20–25`).
* C11-R10 steps 3–5, C12-R23, C12-R26 (`ShortKernel`), C13-R21 — the elimination loops
  (two-level elimination with `_pext_u64`, `solve`, `Constraints::insert`, `kernel`), the
  traversal of the product of designs, and the Gray walks.  `Code11.lean` proves the
  mathematics around them: the pair basis (`Code11.pair_basis`), "every nonzero kernel word
  is visited when its last kernel vector is found" (`Code11.incremental_kernel_complete`),
  the pruning of cosets (`Code12.coset_fixed_coords`, `Code12.mem_span_insert_zmod2`).
* C11-R14, C12-R12 — the exact-key and hashed tables.  Their validity is
  `table_le_size_of_orbit` (`Code08.lean`) and `Code12.tag_mem_table_of_orbit`, under the
  hypothesis that the enumeration behind the table meets every translation class.
* C11-R17 – R19, C12-R11, C12-R17 as PROGRAMS — that `lower`, `pairs`, `pairing`, `onelb`
  and the `triple` / `quad` / `baseline` / `interactions` tables compute the quantities
  whose validity as floors is proved (`Code11.reach_bound`, `Code11.pairing_floor`,
  `Code11.odd_unit_word`, `Code12.interaction_bound`).
* Section 3.3 of the catalogue — the completeness theorem for the three concrete programs.
  The chain `Code11.pure_excluded_of_cover` ∘ `Code11.cover_of_factor` ∘
  (`Code11.code11_leaf_cover` | `Code12.listed_selector_cover_ker`) with
  `Code11.searched_of_refinement`, `Code12.planes_exhaustive`, `Code12.group_cover`,
  `Code13.group_selector` is the pure part; `search_reaches_target` (`Code08.lean`) with
  `Code11.event_merge_step` is the mixed part.  Instantiating their hypotheses for the
  actual inputs was not done.
-/
import QEDVerify
import QEDVerify.Code08

namespace QEDVerify.Code11Open

end QEDVerify.Code11Open
