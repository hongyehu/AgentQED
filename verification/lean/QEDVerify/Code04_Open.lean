/-
code4: statements that are NOT proved — none are left.

This file used to state, with `sorry`, the two ranks computed by `torus.py` (C4-R5):

  rank_edge_rows : Module.finrank (ZMod 2) (rowSpace (Erow (R := ZMod 6))) = 3885
  rank_cube_rows : Module.finrank (ZMod 2) (rowSpace (Crow (R := ZMod 6))) = 3885

Both are now theorems, with the same statements about the definitions of `Code04.lean`:
`QEDVerify.Cert04.rank_edge_rows` and `QEDVerify.Cert04.rank_cube_rows` in `Cert04.lean`.
There the lower bound `rank ≥ 3885` comes from an explicit triangular family of 3885 rows
of the input file's `hx` (checked by `native_decide`, theorem `fam_ok`), the two ranks are
equal by the duality, and the upper bound follows from the six slice parities
(`toric_finrank_ge`).  `Cert04.lean` also discharges the other hypotheses of
`Code04.code4_distance` (the input identities `hZ`, `hX`) for the actual file
`data/code4.json`.

Nothing in `Code04.lean` or `Cert04.lean` depends on this file.
-/
import QEDVerify
