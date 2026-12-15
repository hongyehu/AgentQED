/-
Adapted for `check07g` (code25) from `Check07Sound.lean`: namespace
`QEDVerify.Check07.G`, `checkInput` -> `checkInputG` (`Check07GDef.lean`), `check07_` -> `check07g_`;
`check07g_even` uses either reason for even weight.
The text below is otherwise that of `Check07Sound.lean`.
-/
/-
Soundness of the verified checker `check07` ("short polygon" search for a code of column degree
`deg ≥ 3`; code7: `deg = 4`).  Ported from `Check06Sound.lean`; the differences are the Moore
bound for a general column degree (`hasPolygon_of_card_lt_mooreD`), the even weights from the
covering class instead of an odd column degree, and the exchange of the two sectors.

## Statement

`f : CodeFile` is the content of a code file (`n`, the rows `hx`, the rows `hz`), `sec` the sector
(`Sec.Z`: Z-type operators, syndrome rows `hx`, stabilizers `hz`; `Sec.X`: the other way round).
`rowsC f sec i` / `rowsS f sec k` are these rows as sets of qubits `Fin f.n`
(`Check07Base.lean`), and a nontrivial logical operator of the sector is
`(Sector.ofChecks (rowsC f sec) (rowsS f sec) comm).IsLogical v` (`Basic.lean`): zero syndrome on
every row of `rowsC`, not a sum of rows of `rowsS`.

* `check07g_sound`: if `checkInputG f sec = true` and `checkJob f W D sec j = true` for every
  `j < numJobs f W D sec`, every logical operator of the sector has weight greater than `W`.
* `check07g_sound_parts`: the same when jobs are run in parts.  For every job there must be a split
  depth `E`, a node limit `B` and a list of parts `(R, r)` such that
  `checkPartB f W D sec j E R r B = true` for each of them and every natural number is `r`
  modulo `R` for one of them (`JobParts`).  `checkJob f W D sec j` is the single part
  `E = 0`, `(R, r) = (1, 0)`, `B = 0`.
* `check07g_even`, `check07g_distance`: every zero-syndrome operator has even weight (the first
  `(number of checks) / deg` checks contain every qubit exactly once, which `checkInputG` tests),
  so for even `W` the weight is at least `W + 2`.
* `check07g_distance_exchange`: the jobs are run for the sector `Sec.Z` only.  If in addition
  `checkExchange f pi = true` (the list `pi` is a permutation of the qubits that maps the rows of
  `hx` onto the rows of `hz` and the rows of `hz` onto the rows of `hx`), the bound `W + 2` holds
  for the sector `Sec.X` as well.

`checkInputG`, `checkExchange`, `numJobs`, `checkPartB`, `checkJob` are the functions of
`Check07Def.lean` that the executable `check07` evaluates (`Check07Main.lean`).  `D` is the depth
at which the root enumeration is cut into jobs; the theorems hold for every `D`.

## Structure of the proof

1. `Check07Input.lean` — `checkInputG` establishes `InputOK` (entries in range, the column table,
   `deg ≥ 3` checks through every qubit, the covering class, no two qubits on two checks,
   commutation, the fibre shift); `checkExchange` gives a permutation exchanging the row sets.
2. `Check07Shift.lean` — the powers of the fibre shift are symmetries of the sector that preserve
   the weight on the first half and permute the checks; reversal, rotation and translation of
   polygons.
3. `Check07Enum.lean` (`roots_complete`) — for every chordless polygon with at most
   `gmaxOf deg W` qubits, a translate of it is visited by one of the jobs under its canonical
   name.
4. `Check07Grow.lean` (`rootPart_sound`) — if the growth phase from a root polygon returns `true`
   (in all the parts), no logical operator of least cost and weight at most `W` contains the
   polygon as a shortest polygon.  This is proved for an arbitrary oracle.
5. This file — the Moore bound of a `deg`-regular graph (`mooreD`, tested by `mooreOK`) gives a
   polygon with at most `gmaxOf deg W` qubits in every nonempty zero-syndrome set of weight at
   most `W`; `Code06.exists_lexMin_rooted` (pairing graph, shortest polygon is chordless,
   composition of the symmetry with the lexicographic minimum) puts 3 and 4 together;
   `Code06.excluded_of_row_exchange` carries the result to the other sector.

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check07GInput
import QEDVerify.Check07GGrow
import QEDVerify.Check07GEnum

namespace QEDVerify.Check07.G

open Finset QEDVerify QEDVerify.Code06

/-- Commutation of the checks and the stabilizer rows, as established by `checkInputG`. -/
theorem comm_of_checkInputG (f : CodeFile) (sec : Sec) (hin : checkInputG f sec = true) :
    ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0 :=
  (inputOK_of_checkInputG f sec hin).comm

/-- What has to be recorded for one job: a split depth `E`, a node limit `B` and parts `(R, r)`,
each with `checkPartB … = true`, whose residue classes cover all numbers. -/
def JobParts (f : CodeFile) (W D : ℕ) (sec : Sec) (j : ℕ) : Prop :=
  ∃ (E B : ℕ) (parts : List (ℕ × ℕ)),
    (∀ p ∈ parts, checkPartB f W D sec j E p.1 p.2 B = true) ∧
    (∀ i : ℕ, ∃ p ∈ parts, i % p.1 = p.2)

/-! ### The Moore bound for column degree `d` -/

/-- The fold in `mooreD` is the geometric sum `1 + d + ⋯ + d ^ (h - 1)`. -/
theorem foldl_range_pow (d h : ℕ) :
    (List.range h).foldl (fun a i => a + d ^ i) 0 = ∑ i ∈ Finset.range h, d ^ i := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ, List.foldl_cons,
      List.foldl_nil]

/-- `mooreD d g` for odd and for even `g`, with `d = d' + 1`. -/
theorem mooreD_odd (d' h : ℕ) :
    mooreD (d' + 1) (2 * h + 1) = 1 + (d' + 1) * ∑ i ∈ Finset.range h, d' ^ i := by
  have h1 : (2 * h + 1) % 2 = 1 := by omega
  have h2 : (2 * h + 1) / 2 = h := by omega
  unfold mooreD
  rw [ite_eq_left h1, h2, Nat.add_sub_cancel, foldl_range_pow]

theorem mooreD_even (d' h : ℕ) :
    mooreD (d' + 1) (2 * h) = 2 * ∑ i ∈ Finset.range h, d' ^ i := by
  have h1 : ¬ (2 * h) % 2 = 1 := by omega
  have h2 : (2 * h) / 2 = h := by omega
  unfold mooreD
  rw [ite_eq_right h1, h2, Nat.add_sub_cancel, foldl_range_pow]

/-- **The threshold `gmax` for column degree `d`.**  Let every qubit of the nonempty
zero-syndrome set `L` lie on at least `d ≥ 1` rows, and let distinct rows share at most one qubit.
If `|L| < mooreD d (g + 1)`, there is a polygon inside `L` with at most `g` qubits. -/
theorem hasPolygon_of_card_lt_mooreD {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι]
    {rows : ι → Finset Q} {L : Finset Q} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ q ∈ L, d ≤ (univ.filter fun i => q ∈ rows i).card) (hsq : SquareFree rows)
    (hL : ∀ i, Even (L ∩ rows i).card) (hne : L.Nonempty) (g : ℕ)
    (hcard : L.card < mooreD d (g + 1)) : HasPolygon rows L g := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rcases Nat.even_or_odd' g with ⟨h, rfl | rfl⟩
  · rw [mooreD_odd] at hcard
    exact hasPolygon_of_card_lt_odd hdeg hsq hL hne hcard
  · have e : 2 * h + 1 + 1 = 2 * (h + 1) := by omega
    rw [e, mooreD_even] at hcard
    have h2 := hasPolygon_of_card_lt_even hdeg hsq hL hne hcard
    have h3 : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
    rw [h3] at h2
    exact h2

/-- What `mooreOK` gives: every nonempty zero-syndrome set of weight at most `W` contains a
polygon with at most `gmaxOf deg W` qubits. -/
theorem hasPolygon_of_mooreOK {f : CodeFile} {sec : Sec} (hI : InputOK f sec) {W : ℕ}
    (hok : mooreOK (mkCtx f sec).deg W = true) (L : Finset (Fin f.n)) (hne : L.Nonempty)
    (hL : ∀ i, Even (L ∩ rowsC f sec i).card) (hcard : L.card ≤ W) :
    HasPolygon (rowsC f sec) L (gmaxOf (mkCtx f sec).deg W) := by
  have hW : W < mooreD (mkCtx f sec).deg (gmaxOf (mkCtx f sec).deg W + 1) := by
    simpa only [mooreOK, decide_eq_true_eq] using hok
  have hd := hI.deg_ge
  exact hasPolygon_of_card_lt_mooreD (by omega) (fun q _ => (hI.degq q).ge) hI.squareFree hL hne
    _ (by omega)

/-! ### Jobs -/

/-- The property of a closed path that the growth phase establishes. -/
def RootOK (f : CodeFile) (sec : Sec)
    (comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0) (W : ℕ)
    (p : List ℕ) : Prop :=
  isCanon (mkCtx f sec) p.reverse = true → p.Nodup → ∀ v, ¬ Target f sec comm W p.reverse v

theorem mooreOK_of_jobs (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) :
    mooreOK (mkCtx f sec).deg W = true := by
  by_contra hno
  have hok : (prep f W D sec).ok = false := by
    simpa [prep] using hno
  have hnum : numJobs f W D sec = 1 := by
    simp [numJobs, hok]
  obtain ⟨E, B, parts, hparts, hcover⟩ := hjobs 0 (by rw [hnum]; exact Nat.zero_lt_one)
  obtain ⟨p, hp, -⟩ := hcover 0
  have h := hparts p hp
  simp [checkPartB, runPrepared, hok] at h

theorem jobDone_of_parts (f : CodeFile) (W D : ℕ) (sec : Sec) (hI : InputOK f sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j)
    (hok : mooreOK (mkCtx f sec).deg W = true) :
    ∀ job ∈ frontier (mkCtx f sec) (gmaxOf (mkCtx f sec).deg W) D,
      JobDone (mkCtx f sec) (gmaxOf (mkCtx f sec).deg W) (RootOK f sec hI.comm W) job := by
  intro job hjob
  have hPok : (prep f W D sec).ok = true := by simpa [prep] using hok
  have hsize : (prep f W D sec).jobs.size
      = (frontier (mkCtx f sec) (gmaxOf (mkCtx f sec).deg W) D).length := by
    simp [prep]
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hjob
  have hnum : numJobs f W D sec
      = (frontier (mkCtx f sec) (gmaxOf (mkCtx f sec).deg W) D).length := by
    simp [numJobs, hPok, hsize]
  obtain ⟨E, B, parts, hparts, hcover⟩ := hjobs j (by rw [hnum]; exact hj)
  have hjobget : (prep f W D sec).jobs[j]? = some job := by
    simp [prep, hj, hget]
  intro p hp hcanon hnd v
  refine rootPart_sound theOracle f sec hI W
    { TU.init (mkCtx f sec) W with nodeBudget := B } p.reverse (List.nodup_reverse.2 hnd) E parts
    ?_ hcover v
  intro pr hpr
  have h1 := hparts pr hpr
  have h2 : (runJobG (visit theOracle (mkCtx f sec) W (zeros f.n)
      { TU.init (mkCtx f sec) W with nodeBudget := B } E pr.1 pr.2) (mkCtx f sec)
      (gmaxOf (mkCtx f sec).deg W) job
      { TU.init (mkCtx f sec) W with nodeBudget := B }).1 = true := by
    rw [← runJob_eq]
    have h3 := h1
    simp only [checkPartB, runPrepared, hPok, hjobget, Bool.not_true, Bool.false_eq_true,
      ite_false] at h3
    exact h3
  obtain ⟨u', hu'⟩ := hp TU _ _ h2
  simp only [visit, hcanon, ite_true] at hu'
  exact hu'

/-! ### The theorems -/

/-- **Soundness of the checker, jobs run in parts.** -/
theorem check07g_sound_parts (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInputG f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInputG f sec hin)).IsLogical v →
      W < wt v := by
  intro v hv
  by_contra hle
  have hI := inputOK_of_checkInputG f sec hin
  have hok := mooreOK_of_jobs f W D sec hjobs
  have hdone := jobDone_of_parts f W D sec hI hjobs hok
  have hroots := roots_complete f sec hI (gmaxOf (mkCtx f sec).deg W) D (RootOK f sec hI.comm W)
    hdone
  let Roots : Set (Finset (Fin f.n)) :=
    {S | ∃ p : List ℕ, p.Nodup ∧ (∀ y ∈ p, y < f.n) ∧ S = rowSet f.n p ∧
      ∀ v, ¬ Target f sec hI.comm W p.reverse v}
  have hRoots : ∀ (x : Fin f.n ⊕ Fin (checks f sec).length)
      (c : (tanner (rowsC f sec) Finset.univ).Walk x x), c.IsCycle → Chordless (rowsC f sec) c →
      c.length ≤ 2 * gmaxOf (mkCtx f sec).deg W →
      ∃ σ ∈ shiftG f sec, (qubitsOf c).map σ.toEmbedding ∈ Roots := by
    intro x c hc hch hlen
    obtain ⟨σ, hσ, p, hcanon, hP, hnd, hlt, hset⟩ := hroots x c hc hch hlen
    exact ⟨σ, hσ, p, hnd, hlt, hset, hP hcanon hnd⟩
  obtain ⟨v', hmin, hwt, R, hR, hsub, hgirth⟩ :=
    exists_lexMin_rooted (C := sectorOf f sec hI.comm) (rowsC f sec) (le_refl _)
      hI.squareFree (Sector.blockWt (halfSet f)) (shiftG f sec) ⟨_, refl_mem_shiftG f sec⟩
      (shiftG_isAut hI) (shiftG_blockWt hI) (shiftG_permutesRows hI)
      (hasPolygon_of_mooreOK hI hok) Roots hRoots ⟨v, hv, Nat.le_of_not_lt hle⟩
  obtain ⟨p, hnd, hlt, hRp, hno⟩ := hR
  refine hno v' ⟨hmin, hwt, ?_, ?_⟩
  · intro x hx
    have hxp : x ∈ p := List.mem_reverse.1 hx
    refine ⟨hlt x hxp, ?_⟩
    have hmem : (⟨x, hlt x hxp⟩ : Fin f.n) ∈ R := by
      rw [hRp]
      exact mem_rowSet.2 hxp
    exact mem_supp.1 (hsub hmem)
  · intro x c hc
    have hcard : R.card = p.reverse.length := by
      rw [hRp, Grow.card_rowSet p hnd hlt, List.length_reverse]
    rw [← hcard]
    exact hgirth x c hc

/-- **Soundness of the checker.**  If `checkInputG` accepts the file and every job returns `true`,
the sector has no logical operator of weight at most `W`. -/
theorem check07g_sound (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInputG f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → checkJob f W D sec j = true) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInputG f sec hin)).IsLogical v →
      W < wt v := by
  refine check07g_sound_parts f W D sec hin (fun j hj => ⟨0, 0, [(1, 0)], ?_, ?_⟩)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact hjobs j hj
  · intro i
    exact ⟨(1, 0), List.mem_singleton.2 rfl, Nat.mod_one i⟩

/-- **Even weight.**  If `checkInputG` accepts the file, every zero-syndrome operator of the
sector has even weight: the all-ones vector is a sum of checks, either of the checks of the
covering class (which contain every qubit exactly once) or of all checks (odd column degree). -/
theorem check07g_even (f : CodeFile) (sec : Sec) (hin : checkInputG f sec = true)
    (v : Fin f.n → ZMod 2) (hv : v ∈ kerOf (rowsC f sec)) : Even (wt v) := by
  have hI := inputOK_of_checkInputG f sec hin
  rcases hI.evenSrc with hcov | hodd
  · exact even_wt_of_ones_check
      (isCheck_ones_of_partition (rowsC f sec) (coverSet f sec) hcov) hv
  · refine even_wt_of_ones_check (isCheck_ones_of_odd_cover (rowsC f sec) Finset.univ ?_) hv
    intro q
    rw [hI.degq q]
    exact hodd

/-- **The distance bound.**  For an even cutoff `W`, the same hypotheses give `d ≥ W + 2` for the
sector. -/
theorem check07g_distance (f : CodeFile) (W D : ℕ) (sec : Sec) (hW : Even W)
    (hin : checkInputG f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInputG f sec hin)).IsLogical v →
      W + 2 ≤ wt v := by
  intro v hv
  have h1 := check07g_sound_parts f W D sec hin hjobs v hv
  have h2 := check07g_even f sec hin v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

/-- **The other sector by the exchange: the jobs are run for sector Z only.**  If `checkInputG`
accepts the file for the sector `Sec.Z`, the jobs of that sector return `true`, and
`checkExchange` accepts a permutation `pi` of the qubits exchanging the rows of `hx` and `hz`,
then the sector `Sec.X` (syndrome rows `hz`, stabilizers `hx`) has `d ≥ W + 2` as well. -/
theorem check07g_distance_exchange (f : CodeFile) (W D : ℕ) (pi : List ℕ) (hW : Even W)
    (hin : checkInputG f Sec.Z = true) (hex : checkExchange f pi = true)
    (hjobs : ∀ j, j < numJobs f W D Sec.Z → JobParts f W D Sec.Z j) :
    ∀ v, (Sector.ofChecks (rowsC f Sec.X) (rowsS f Sec.X)
        (fun i k => by
          rw [Code06.parityOn_indicator_comm]; exact comm_of_checkInputG f Sec.Z hin k i)).IsLogical v →
      W + 2 ≤ wt v := by
  have hI := inputOK_of_checkInputG f Sec.Z hin
  obtain ⟨π, h1, h2⟩ := exchange_of_checkExchange f pi hex hI.row_lt hI.stab_lt
  have hZ : (Sector.ofChecks (rowsC f Sec.Z) (rowsS f Sec.Z)
      (comm_of_checkInputG f Sec.Z hin)).Excluded (W + 1) :=
    fun v hv => check07g_distance f W D Sec.Z hW hin hjobs v hv
  have hX := excluded_of_row_exchange (rowsC f Sec.Z) (rowsS f Sec.Z)
    (comm_of_checkInputG f Sec.Z hin) π h1 h2 hZ
  intro v hv
  have h3 : W + 1 < wt v := hX v hv
  omega

end QEDVerify.Check07.G

/-! ### Axiom audit (only `propext`, `Classical.choice`, `Quot.sound` may appear) -/

#print axioms QEDVerify.Check07.G.check07g_sound_parts
#print axioms QEDVerify.Check07.G.check07g_sound
#print axioms QEDVerify.Check07.G.check07g_even
#print axioms QEDVerify.Check07.G.check07g_distance
#print axioms QEDVerify.Check07.G.check07g_distance_exchange
