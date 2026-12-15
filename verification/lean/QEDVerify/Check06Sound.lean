/-
Soundness of the verified checker `check06` ("short polygon" search: code6, code10).

## Statement

`f : CodeFile` is the content of a code file (`n`, the rows `hx`, the rows `hz`), `sec` the sector
(`Sec.Z`: Z-type operators, syndrome rows `hx`, stabilizers `hz`; `Sec.X`: the other way round).
`rowsC f sec i` / `rowsS f sec k` are these rows as sets of qubits `Fin f.n`
(`Check06Base.lean`), and a nontrivial logical operator of the sector is
`(Sector.ofChecks (rowsC f sec) (rowsS f sec) comm).IsLogical v` (`Basic.lean`): zero syndrome on
every row of `rowsC`, not a sum of rows of `rowsS`.

* `check06_sound`: if `checkInput f sec = true` and `checkJob f W D sec j = true` for every
  `j < numJobs f W D sec`, every logical operator of the sector has weight greater than `W`.
* `check06_sound_parts`: the same when jobs are run in parts.  For every job there must be a split
  depth `E`, a node limit `B` and a list of parts `(R, r)` such that
  `checkPartB f W D sec j E R r B = true` for each of them and every natural number is `r`
  modulo `R` for one of them (`JobParts`).  `checkJob f W D sec j` is the single part
  `E = 0`, `(R, r) = (1, 0)`, `B = 0`.
* `check06_even`, `check06_distance`: every zero-syndrome operator has even weight (each qubit
  lies on three checks), so for even `W` the weight is at least `W + 2`.

`checkInput`, `numJobs`, `checkPartB`, `checkJob` are the functions of `Check06Def.lean` that the
executable `check06` evaluates (`Check06Main.lean`).  `D` is the depth at which the root
enumeration is cut into jobs; the theorems hold for every `D`.

## Structure of the proof

1. `Check06Input.lean` — `checkInput` establishes `InputOK` (entries in range, the column table,
   three checks through every qubit, no two qubits on two checks, commutation, the fibre shift).
2. `Check06Shift.lean` — the powers of the fibre shift are symmetries of the sector that preserve
   the weight on the first half and permute the checks; reversal, rotation and translation of
   polygons.
3. `Check06Enum.lean` (`roots_complete`) — for every chordless polygon with at most `gmaxOf W`
   qubits, a translate of it is visited by one of the jobs under its canonical name.
4. `Check06Grow.lean` (`rootPart_sound`) — if the growth phase from a root polygon returns `true`
   (in all the parts), no logical operator of least cost and weight at most `W` contains the
   polygon as a shortest polygon.  This is proved for an arbitrary oracle.
5. This file — `Code06.exists_lexMin_rooted_cubic` (Moore bound, pairing graph, shortest polygon
   is chordless, composition of the symmetry with the lexicographic minimum) puts 3 and 4
   together.

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check06Input
import QEDVerify.Check06Grow
import QEDVerify.Check06Enum

namespace QEDVerify.Check06

open Finset QEDVerify QEDVerify.Code06

/-- Commutation of the checks and the stabilizer rows, as established by `checkInput`. -/
theorem comm_of_checkInput (f : CodeFile) (sec : Sec) (hin : checkInput f sec = true) :
    ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0 :=
  (inputOK_of_checkInput f sec hin).comm

/-- What has to be recorded for one job: a split depth `E`, a node limit `B` and parts `(R, r)`,
each with `checkPartB … = true`, whose residue classes cover all numbers. -/
def JobParts (f : CodeFile) (W D : ℕ) (sec : Sec) (j : ℕ) : Prop :=
  ∃ (E B : ℕ) (parts : List (ℕ × ℕ)),
    (∀ p ∈ parts, checkPartB f W D sec j E p.1 p.2 B = true) ∧
    (∀ i : ℕ, ∃ p ∈ parts, i % p.1 = p.2)

theorem mooreC_eq (g : ℕ) : mooreC g = mooreCubic g := rfl

/-- The property of a closed path that the growth phase establishes. -/
def RootOK (f : CodeFile) (sec : Sec)
    (comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0) (W : ℕ)
    (p : List ℕ) : Prop :=
  isCanon (mkCtx f sec) p.reverse = true → p.Nodup → ∀ v, ¬ Target f sec comm W p.reverse v

theorem mooreOK_of_jobs (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) : mooreOK W = true := by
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
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) (hok : mooreOK W = true) :
    ∀ job ∈ frontier (mkCtx f sec) (gmaxOf W) D,
      JobDone (mkCtx f sec) (gmaxOf W) (RootOK f sec hI.comm W) job := by
  intro job hjob
  have hPok : (prep f W D sec).ok = true := by simpa [prep] using hok
  have hsize : (prep f W D sec).jobs.size = (frontier (mkCtx f sec) (gmaxOf W) D).length := by
    simp [prep]
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hjob
  have hnum : numJobs f W D sec = (frontier (mkCtx f sec) (gmaxOf W) D).length := by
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
      { TU.init (mkCtx f sec) W with nodeBudget := B } E pr.1 pr.2) (mkCtx f sec) (gmaxOf W) job
      { TU.init (mkCtx f sec) W with nodeBudget := B }).1 = true := by
    rw [← runJob_eq]
    have h3 := h1
    simp only [checkPartB, runPrepared, hPok, hjobget, Bool.not_true, Bool.false_eq_true,
      ite_false] at h3
    exact h3
  obtain ⟨u', hu'⟩ := hp TU _ _ h2
  simp only [visit, hcanon, ite_true] at hu'
  exact hu'

/-- **Soundness of the checker, jobs run in parts.** -/
theorem check06_sound_parts (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W < wt v := by
  intro v hv
  by_contra hle
  have hI := inputOK_of_checkInput f sec hin
  have hok := mooreOK_of_jobs f W D sec hjobs
  have hW : W < mooreCubic (gmaxOf W + 1) := by
    have := hok
    simp only [mooreOK, decide_eq_true_eq] at this
    exact this
  have hdone := jobDone_of_parts f W D sec hI hjobs hok
  have hroots := roots_complete f sec hI (gmaxOf W) D (RootOK f sec hI.comm W) hdone
  let Roots : Set (Finset (Fin f.n)) :=
    {S | ∃ p : List ℕ, p.Nodup ∧ (∀ y ∈ p, y < f.n) ∧ S = rowSet f.n p ∧
      ∀ v, ¬ Target f sec hI.comm W p.reverse v}
  have hRoots : ∀ (x : Fin f.n ⊕ Fin (checks f sec).length)
      (c : (tanner (rowsC f sec) Finset.univ).Walk x x), c.IsCycle → Chordless (rowsC f sec) c →
      c.length ≤ 2 * gmaxOf W → ∃ σ ∈ shiftG f sec, (qubitsOf c).map σ.toEmbedding ∈ Roots := by
    intro x c hc hch hlen
    obtain ⟨σ, hσ, p, hcanon, hP, hnd, hlt, hset⟩ := hroots x c hc hch hlen
    exact ⟨σ, hσ, p, hnd, hlt, hset, hP hcanon hnd⟩
  have hdeg : ∀ q : Fin f.n, 3 ≤ (Finset.univ.filter fun i => q ∈ rowsC f sec i).card := by
    intro q
    rw [hI.deg3 q]
  obtain ⟨v', hmin, hwt, R, hR, hsub, hgirth⟩ :=
    exists_lexMin_rooted_cubic (C := sectorOf f sec hI.comm) (rowsC f sec) (le_refl _) hdeg
      hI.squareFree (Sector.blockWt (halfSet f)) (shiftG f sec) ⟨_, refl_mem_shiftG f sec⟩
      (shiftG_isAut hI) (shiftG_blockWt hI) (shiftG_permutesRows hI) hW Roots hRoots
      ⟨v, hv, Nat.le_of_not_lt hle⟩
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

/-- **Soundness of the checker.**  If `checkInput` accepts the file and every job returns `true`,
the sector has no logical operator of weight at most `W`. -/
theorem check06_sound (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → checkJob f W D sec j = true) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W < wt v := by
  refine check06_sound_parts f W D sec hin (fun j hj => ⟨0, 0, [(1, 0)], ?_, ?_⟩)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact hjobs j hj
  · intro i
    exact ⟨(1, 0), List.mem_singleton.2 rfl, Nat.mod_one i⟩

/-- **Even weight.**  If `checkInput` accepts the file, every zero-syndrome operator of the
sector has even weight (every qubit lies on exactly three checks). -/
theorem check06_even (f : CodeFile) (sec : Sec) (hin : checkInput f sec = true)
    (v : Fin f.n → ZMod 2) (hv : v ∈ kerOf (rowsC f sec)) : Even (wt v) := by
  have hI := inputOK_of_checkInput f sec hin
  refine even_wt_of_ones_check (isCheck_ones_of_odd_cover (rowsC f sec) Finset.univ ?_) hv
  intro q
  rw [hI.deg3 q]
  decide

/-- **The distance bound.**  For an even cutoff `W`, the same hypotheses give `d ≥ W + 2` for the
sector. -/
theorem check06_distance (f : CodeFile) (W D : ℕ) (sec : Sec) (hW : Even W)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W + 2 ≤ wt v := by
  intro v hv
  have h1 := check06_sound_parts f W D sec hin hjobs v hv
  have h2 := check06_even f sec hin v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify.Check06

/-! ### Axiom audit (only `propext`, `Classical.choice`, `Quot.sound` may appear) -/

#print axioms QEDVerify.Check06.check06_sound_parts
#print axioms QEDVerify.Check06.check06_sound
#print axioms QEDVerify.Check06.check06_even
#print axioms QEDVerify.Check06.check06_distance
