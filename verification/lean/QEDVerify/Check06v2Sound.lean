/-
Soundness of the verified checker `check06v2` (generation 2 of the "short polygon" checker: torus
translations; code17, code18, code19, code20, code26, code27, code28).

## Statement

`f : CodeFile` is the content of a code file (`n`, the rows `hx`, the rows `hz`), `sec` the sector
(`Sec.Z`: Z-type operators, syndrome rows `hx`, stabilizers `hz`; `Sec.X`: the other way round).
`rowsC f sec i` / `rowsS f sec k` are these rows as sets of qubits `Fin f.n`
(`Check06Base.lean`), and a nontrivial logical operator of the sector is
`(Sector.ofChecks (rowsC f sec) (rowsS f sec) comm).IsLogical v` (`Basic.lean`): zero syndrome on
every row of `rowsC`, not a sum of rows of `rowsS`.

* `check06v2_sound`: if `checkInput2 f sec = true` and `checkJob2 f W D sec j = true` for every
  `j < Check06.numJobs f W D sec`, every logical operator of the sector has weight greater than
  `W`.
* `check06v2_sound_parts`: the same when jobs are run in parts (`JobParts2`: for every job a split
  depth `E`, a node limit `B` and parts `(R, r)` with `checkPartB2 f W D sec j E R r B = true`
  whose residue classes cover all numbers).
* `check06v2_even`, `check06v2_distance`: every zero-syndrome operator has even weight (each
  qubit lies on three checks), so for even `W` the weight is at least `W + 2`.

`checkInput2`, `checkPartB2`, `checkJob2` are the functions of `Check06v2Def.lean` that the
executable `check06v2` evaluates (`Check06v2Main.lean`); the job list (`Check06.numJobs`) is that
of generation 1.

## Structure of the proof

Generation 2 differs from generation 1 only in the test that decides which enumerated root
polygons are grown (`isCanon2` instead of `isCanon`).  Accordingly:

1. `checkInput2` contains `checkInput`, so `Check06.inputOK_of_checkInput` gives `InputOK`; the
   additional test `torusOK` gives `TorusOK` (`Check06v2Torus.lean`).
2. `Check06v2Torus.lean` — the group `autG` of row-set-preserving, first-half-weight-preserving
   permutations contains the powers of the fibre shift and all torus translations.
3. `Check06v2Canon.lean` (`roots_complete2`) — for every chordless polygon with at most `gmaxOf W`
   qubits, an image of it under a member of `autG` is visited by one of the jobs under a name
   that `isCanon2` accepts.  It uses the enumeration lemma `Check06.P_of_rooted` of generation 1
   unchanged.
4. `Check06.rootPart_sound` (generation 1, unchanged, proved for every oracle) — if the growth
   phase from a root polygon returns `true`, no logical operator of least cost and weight at most
   `W` contains the polygon as a shortest polygon.
5. This file — `Code06.exists_lexMin_rooted_cubic` with the group `autG` puts 3 and 4 together.

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check06v2Canon
import QEDVerify.Check06Grow
import QEDVerify.Check06Sound

namespace QEDVerify.Check06v2

open Finset QEDVerify QEDVerify.Code06 QEDVerify.Check06

theorem checkInput_of_checkInput2 (f : CodeFile) (sec : Sec) (h : checkInput2 f sec = true) :
    checkInput f sec = true := by
  unfold checkInput2 at h
  rw [Bool.and_eq_true] at h
  exact h.1

theorem torusOK_of_checkInput2 (f : CodeFile) (sec : Sec) (h : checkInput2 f sec = true) :
    TorusOK f sec (shapeOf f sec).1 (shapeOf f sec).2 := by
  unfold checkInput2 at h
  rw [Bool.and_eq_true] at h
  exact torusOK_spec h.2

/-- Commutation of the checks and the stabilizer rows, as established by `checkInput2`. -/
theorem comm_of_checkInput2 (f : CodeFile) (sec : Sec) (hin : checkInput2 f sec = true) :
    ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0 :=
  comm_of_checkInput f sec (checkInput_of_checkInput2 f sec hin)

/-- What has to be recorded for one job: a split depth `E`, a node limit `B` and parts `(R, r)`,
each with `checkPartB2 … = true`, whose residue classes cover all numbers. -/
def JobParts2 (f : CodeFile) (W D : ℕ) (sec : Sec) (j : ℕ) : Prop :=
  ∃ (E B : ℕ) (parts : List (ℕ × ℕ)),
    (∀ p ∈ parts, checkPartB2 f W D sec j E p.1 p.2 B = true) ∧
    (∀ i : ℕ, ∃ p ∈ parts, i % p.1 = p.2)

/-- The property of a closed path that the growth phase establishes. -/
def RootOK2 (f : CodeFile) (sec : Sec)
    (comm : ∀ i k, parityOn (rowsC f sec i) (indicator (rowsS f sec k)) = 0) (W : ℕ)
    (p : List ℕ) : Prop :=
  isCanon2 (mkCtx f sec) (shapeOf f sec).1 (shapeOf f sec).2 p.reverse = true → p.Nodup →
    ∀ v, ¬ Target f sec comm W p.reverse v

theorem runJob2_eq {U : Type} (orc : Oracle U) (cx : Ctx) (a b W gmax : ℕ) (z0 : St) (u0 : U)
    (E R r : ℕ) (job : Job) (u : U) :
    runJob2 orc cx a b W gmax z0 u0 E R r job u =
      runJobG (visit2 orc cx a b W z0 u0 E R r) cx gmax job u := by
  cases job <;> rfl

theorem mooreOK_of_jobs2 (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts2 f W D sec j) : mooreOK W = true := by
  by_contra hno
  have hok : (prep f W D sec).ok = false := by
    simpa [prep] using hno
  have hnum : numJobs f W D sec = 1 := by
    simp [numJobs, hok]
  obtain ⟨E, B, parts, hparts, hcover⟩ := hjobs 0 (by rw [hnum]; exact Nat.zero_lt_one)
  obtain ⟨p, hp, -⟩ := hcover 0
  have h := hparts p hp
  simp [checkPartB2, runPrepared2, hok] at h

theorem jobDone_of_parts2 (f : CodeFile) (W D : ℕ) (sec : Sec) (hI : InputOK f sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts2 f W D sec j) (hok : mooreOK W = true) :
    ∀ job ∈ frontier (mkCtx f sec) (gmaxOf W) D,
      JobDone (mkCtx f sec) (gmaxOf W) (RootOK2 f sec hI.comm W) job := by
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
  have h2 : (runJobG (visit2 theOracle (mkCtx f sec) (shapeOf f sec).1 (shapeOf f sec).2 W
      (zeros f.n) { TU.init (mkCtx f sec) W with nodeBudget := B } E pr.1 pr.2) (mkCtx f sec)
      (gmaxOf W) job { TU.init (mkCtx f sec) W with nodeBudget := B }).1 = true := by
    rw [← runJob2_eq]
    have h3 := h1
    simp only [checkPartB2, runPrepared2, hPok, hjobget, Bool.not_true, Bool.false_eq_true,
      ite_false] at h3
    exact h3
  obtain ⟨u', hu'⟩ := hp TU _ _ h2
  simp only [visit2, hcanon, ite_true] at hu'
  exact hu'

/-- **Soundness of the checker, generation 2, jobs run in parts.** -/
theorem check06v2_sound_parts (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInput2 f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts2 f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput2 f sec hin)).IsLogical v →
      W < wt v := by
  intro v hv
  by_contra hle
  have hI := inputOK_of_checkInput f sec (checkInput_of_checkInput2 f sec hin)
  have hT := torusOK_of_checkInput2 f sec hin
  have hok := mooreOK_of_jobs2 f W D sec hjobs
  have hW : W < mooreCubic (gmaxOf W + 1) := by
    have := hok
    simp only [mooreOK, decide_eq_true_eq] at this
    exact this
  have hdone := jobDone_of_parts2 f W D sec hI hjobs hok
  have hroots := roots_complete2 f sec hI hT (gmaxOf W) D (RootOK2 f sec hI.comm W) hdone
  let Roots : Set (Finset (Fin f.n)) :=
    {S | ∃ p : List ℕ, p.Nodup ∧ (∀ y ∈ p, y < f.n) ∧ S = rowSet f.n p ∧
      ∀ v, ¬ Target f sec hI.comm W p.reverse v}
  have hRoots : ∀ (x : Fin f.n ⊕ Fin (checks f sec).length)
      (c : (tanner (rowsC f sec) Finset.univ).Walk x x), c.IsCycle → Chordless (rowsC f sec) c →
      c.length ≤ 2 * gmaxOf W → ∃ σ ∈ autG f sec, (qubitsOf c).map σ.toEmbedding ∈ Roots := by
    intro x c hc hch hlen
    obtain ⟨σ, hσ, p, hcanon, hP, hnd, hlt, hset⟩ := hroots x c hc hch hlen
    exact ⟨σ, hσ, p, hnd, hlt, hset, hP hcanon hnd⟩
  have hdeg : ∀ q : Fin f.n, 3 ≤ (Finset.univ.filter fun i => q ∈ rowsC f sec i).card := by
    intro q
    rw [hI.deg3 q]
  obtain ⟨v', hmin, hwt, R, hR, hsub, hgirth⟩ :=
    exists_lexMin_rooted_cubic (C := sectorOf f sec hI.comm) (rowsC f sec) (le_refl _) hdeg
      hI.squareFree (Sector.blockWt (halfSet f)) (autG f sec) ⟨_, refl_mem_autG f sec⟩
      (autG_isAut hI) autG_blockWt (autG_permutesRows hI) hW Roots hRoots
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

/-- **Soundness of the checker, generation 2.**  If `checkInput2` accepts the file and every job
returns `true`, the sector has no logical operator of weight at most `W`. -/
theorem check06v2_sound (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInput2 f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → checkJob2 f W D sec j = true) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput2 f sec hin)).IsLogical v →
      W < wt v := by
  refine check06v2_sound_parts f W D sec hin (fun j hj => ⟨0, 0, [(1, 0)], ?_, ?_⟩)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact hjobs j hj
  · intro i
    exact ⟨(1, 0), List.mem_singleton.2 rfl, Nat.mod_one i⟩

/-- **Even weight.**  If `checkInput2` accepts the file, every zero-syndrome operator of the
sector has even weight (every qubit lies on exactly three checks). -/
theorem check06v2_even (f : CodeFile) (sec : Sec) (hin : checkInput2 f sec = true)
    (v : Fin f.n → ZMod 2) (hv : v ∈ kerOf (rowsC f sec)) : Even (wt v) :=
  check06_even f sec (checkInput_of_checkInput2 f sec hin) v hv

/-- **The distance bound.**  For an even cutoff `W`, the same hypotheses give `d ≥ W + 2` for the
sector. -/
theorem check06v2_distance (f : CodeFile) (W D : ℕ) (sec : Sec) (hW : Even W)
    (hin : checkInput2 f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobParts2 f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput2 f sec hin)).IsLogical v →
      W + 2 ≤ wt v := by
  intro v hv
  have h1 := check06v2_sound_parts f W D sec hin hjobs v hv
  have h2 := check06v2_even f sec hin v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify.Check06v2

/-! ### Axiom audit (only `propext`, `Classical.choice`, `Quot.sound` may appear) -/

#print axioms QEDVerify.Check06v2.check06v2_sound_parts
#print axioms QEDVerify.Check06v2.check06v2_sound
#print axioms QEDVerify.Check06v2.check06v2_even
#print axioms QEDVerify.Check06v2.check06v2_distance
