/-
Soundness of the verified checker `check24` (`Check24Def.lean`).

`check24` runs the trusted part of `check06` unchanged (`checkInput`, `prep`, `runPrepared`,
the growth phase with its verified witnesses and cuts) with the oracle `theOracle` of
`Check06Def.lean` started from the state `initW` instead of `TU.init`.  The growth lemma
`Check06.rootPart_sound` holds for every oracle and every initial oracle state, and the root
enumeration lemma `Check06.roots_complete` does not mention the oracle, so the proof is that of
`Check06Sound.lean` with `initW` in place of `TU.init`.

* `check24_sound_parts`: if `checkInput f sec = true` and, for every job, parts with
  `checkPartBW … = true` cover all residues (`JobPartsW`), every logical operator of the sector
  has weight greater than `W`.
* `check24_sound`: the same with every job run as a whole (`checkJobW`).
* `check24_distance`: for even `W`, every logical operator has weight at least `W + 2` (even
  weight is `Check06.check06_even`: each qubit lies on three checks, tested by `checkInput`).

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check24Def
import QEDVerify.Check06Sound

namespace QEDVerify.Check24

open Finset QEDVerify QEDVerify.Code06 QEDVerify.Check06

/-- What has to be recorded for one job: a split depth `E`, a node limit `B` and parts `(R, r)`,
each with `checkPartBW … = true`, whose residue classes cover all numbers. -/
def JobPartsW (f : CodeFile) (W D : ℕ) (sec : Sec) (j : ℕ) : Prop :=
  ∃ (E B : ℕ) (parts : List (ℕ × ℕ)),
    (∀ p ∈ parts, checkPartBW f W D sec j E p.1 p.2 B = true) ∧
    (∀ i : ℕ, ∃ p ∈ parts, i % p.1 = p.2)

theorem mooreOK_of_jobsW (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobPartsW f W D sec j) : mooreOK W = true := by
  by_contra hno
  have hok : (prep f W D sec).ok = false := by
    simpa [prep] using hno
  have hnum : numJobs f W D sec = 1 := by
    simp [numJobs, hok]
  obtain ⟨E, B, parts, hparts, hcover⟩ := hjobs 0 (by rw [hnum]; exact Nat.zero_lt_one)
  obtain ⟨p, hp, -⟩ := hcover 0
  have h := hparts p hp
  simp [checkPartBW, runPrepared, hok] at h

theorem jobDone_of_partsW (f : CodeFile) (W D : ℕ) (sec : Sec) (hI : InputOK f sec)
    (hjobs : ∀ j, j < numJobs f W D sec → JobPartsW f W D sec j) (hok : mooreOK W = true) :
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
    { initW (mkCtx f sec) W with nodeBudget := B } p.reverse (List.nodup_reverse.2 hnd) E parts
    ?_ hcover v
  intro pr hpr
  have h1 := hparts pr hpr
  have h2 : (runJobG (visit theOracle (mkCtx f sec) W (zeros f.n)
      { initW (mkCtx f sec) W with nodeBudget := B } E pr.1 pr.2) (mkCtx f sec) (gmaxOf W) job
      { initW (mkCtx f sec) W with nodeBudget := B }).1 = true := by
    rw [← runJob_eq]
    have h3 := h1
    simp only [checkPartBW, runPrepared, hPok, hjobget, Bool.not_true, Bool.false_eq_true,
      ite_false] at h3
    exact h3
  obtain ⟨u', hu'⟩ := hp TU _ _ h2
  simp only [visit, hcanon, ite_true] at hu'
  exact hu'

/-- **Soundness of `check24`, jobs run in parts.** -/
theorem check24_sound_parts (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobPartsW f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W < wt v := by
  intro v hv
  by_contra hle
  have hI := inputOK_of_checkInput f sec hin
  have hok := mooreOK_of_jobsW f W D sec hjobs
  have hW : W < mooreCubic (gmaxOf W + 1) := by
    have := hok
    simp only [mooreOK, decide_eq_true_eq] at this
    exact this
  have hdone := jobDone_of_partsW f W D sec hI hjobs hok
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

/-- **Soundness of `check24`.**  If `checkInput` accepts the file and every job returns `true`,
the sector has no logical operator of weight at most `W`. -/
theorem check24_sound (f : CodeFile) (W D : ℕ) (sec : Sec)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → checkJobW f W D sec j = true) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W < wt v := by
  refine check24_sound_parts f W D sec hin (fun j hj => ⟨0, 0, [(1, 0)], ?_, ?_⟩)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact hjobs j hj
  · intro i
    exact ⟨(1, 0), List.mem_singleton.2 rfl, Nat.mod_one i⟩

/-- **The distance bound.**  For an even cutoff `W`, every logical operator of the sector has
weight at least `W + 2`. -/
theorem check24_distance (f : CodeFile) (W D : ℕ) (sec : Sec) (hW : Even W)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W D sec → JobPartsW f W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W + 2 ≤ wt v := by
  intro v hv
  have h1 := check24_sound_parts f W D sec hin hjobs v hv
  have h2 := check06_even f sec hin v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify.Check24

/-! ### Axiom audit (only `propext`, `Classical.choice`, `Quot.sound` may appear) -/

#print axioms QEDVerify.Check24.check24_sound_parts
#print axioms QEDVerify.Check24.check24_sound
#print axioms QEDVerify.Check24.check24_distance
