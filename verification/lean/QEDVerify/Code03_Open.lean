/-
code3 / code5: statements that are NOT proved.

Nothing is left in this file: it contains no statement and no `sorry`.

The four numerical facts that were stated here with `sorry` (C3-R8, C5-R8: the minimum
weights of the factor codes, and words attaining them) are now proved in `Cert03.lean`,
namespace `QEDVerify.Cert03`, with `circ`, `F3 = {0,1,6}`, `F5 = {0,1,16}` of `Code03.lean`:

    factor63_min_weight : ∀ x : ZMod 63 → ZMod 2, x ≠ 0 → circ F3 *ᵥ x = 0 → 32 ≤ wt x
    factor63_attained   : ∃ a : ZMod 63 → ZMod 2, a ≠ 0 ∧ circ F3 *ᵥ a = 0 ∧ wt a = 32
    factor85_min_weight : ∀ x : ZMod 85 → ZMod 2, x ≠ 0 → circ F5 *ᵥ x = 0 → 40 ≤ wt x
    factor85_attained   : ∃ a : ZMod 85 → ZMod 2, a ≠ 0 ∧ circ F5 *ᵥ a = 0 ∧ wt a = 40

They are proved by the reduction "a kernel word of the circulant {0,1,k} satisfies
x[i+k] = x[i] + x[i+1], so it is determined by its first k entries"
(`Cert03.eq_of_isRec`, `Cert03.trinomial_min_weight`) and an enumeration of the 2^6, resp.
2^16, candidate words evaluated by the Lean kernel (`Cert03.factorCheck63`,
`Cert03.factorCheck85`, `decide +kernel`).  Axioms: `propext`, `Classical.choice`,
`Quot.sound` only.

The input identities (`hZ`, `hX` of `Code03.code3_distance` / `code5_distance`) are
discharged in `Cert03.lean` as well, from the files `data/code3.json`, `data/code5.json`;
see the header of that file for what is trusted there.

(G-R5, the recursive search of `generic.py`, was never here: it is proved for a Lean model
of the recursion in `Code03.lean`, `search_sound` and `search_complete`.)
-/
import QEDVerify

namespace QEDVerify.Code03.Open

end QEDVerify.Code03.Open
