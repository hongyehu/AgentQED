/-
Soundness of the verified checker `check08` ("slices with a shared budget": code8, code9).

## What is proved

`check08_sound`: let `f` be a parsed input file (`n`, the rows `hx`, the rows `hz`), `W` a
cutoff and `sec` a sector.  If

* `checkInput f = true` (the tables that the checker builds for both sectors of `f` have every
  property the proof uses, and the rows of `hx` and `hz` commute), and
* `checkJob f W sec j = true` for every job `j < numJobs f W sec`,

then the sector `sec` of the CSS code of `f` has no nontrivial logical operator of weight `≤ W`:

  `∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) _).IsLogical v → W < wt v`.

For `sec = Sec.Z` the checks are the rows of `hx` and the stabilizers the rows of `hz` (Z-type
operators); for `sec = Sec.X` the roles are exchanged.  `checks f sec i` is row `i` as a set of
qubits `Fin f.n` (`rowSet`); `Sector.ofChecks`, `IsLogical`, `wt` are those of `Basic.lean`.
The proof of commutation that `Sector.ofChecks` needs is `check08_comm`, derived from
`checkInput`.  No property of the code is a hypothesis.

`checkInput`, `numJobs`, `checkJob` are the functions of `Check08Def.lean`; the executable
`check08` (`Check08Main.lean`) evaluates exactly these on the file it is given.  So "every job
printed `true` and `checkInput` printed `true`" gives the lower bound `d ≥ W + 1` for that
sector of that file, up to the trust below.

## What the checker does (and what the proof uses)

See the header of `Check08Def.lean`.  The rules used, with the lemma that justifies each:

* cell decomposition of the syndrome — `wordOf_cells` (`Check08Bridge`);
* a minimum-weight logical occupies one slice or two neighbouring slices — `admissible_of_min`
  (`Check08Wlog`, on `Code08.exists_logical_block`);
* translation normalisation of the root slice — `exists_normal` (`Check08Wlog`, on
  `Code08.isAut_ofChecks`); the root slice is chosen from the slice weights alone, which the
  translation preserves, so the two choices compose;
* the least event and the floors it implies, the cap — `exists_least`, `evFloor_le_of_least`,
  `le_capFor` (`Check08Search`);
* popcount floor and zero-target floor — `cellLB_le` (`Check08Listing`), `cellFloor_le`;
* completeness of the local listing — `listing_compl` (`Check08Listing`);
* the search follows the target to its leaf — `search_complete` (`Check08Search`);
* the span test only accepts sums of stabilizer rows — `inSpan_sound` (`Check08Bridge`).

Not used by this checker (the solver's programs use them): stabilizer majority, pair-correlation
floors, matching bounds, the affine shortcut, the three-edge dictionary, the common-parity rule.

## What is trusted

The Lean kernel, the definitions of `Basic.lean`, the three standard axioms, and — for the
passage from this theorem to a statement about a file — the Lean compiler and runtime that
evaluate `checkInput` and `checkJob` natively, including Lean's JSON parser.
-/
import QEDVerify.Check08Search
import QEDVerify.Check08Wlog

namespace QEDVerify.Check08

open QEDVerify

theorem checkInput_parts {f : CodeFile} (h : checkInput f = true) :
    checkCtx f .Z (mkCtx f .Z) = true ∧ checkCtx f .X (mkCtx f .X) = true ∧ commOK f = true := by
  unfold checkInput at h
  obtain ⟨h1, h2⟩ := Bridge.and_true' h
  obtain ⟨h3, h4⟩ := Bridge.and_true' h1
  exact ⟨h3, h4, h2⟩

theorem checkCtx_of_input {f : CodeFile} (h : checkInput f = true) (sec : Sec) :
    checkCtx f sec (mkCtx f sec) = true := by
  cases sec
  · exact (checkInput_parts h).1
  · exact (checkInput_parts h).2.1

/-- The checks and the stabilizers of either sector commute, for a file that passes
`checkInput`. -/
theorem check08_comm {f : CodeFile} (h : checkInput f = true) (sec : Sec) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 :=
  comm_of_commOK (checkInput_parts h).2.2 sec

/-- "Every job is accepted" in terms of the job list. -/
theorem jobs_of_checkJob {f : CodeFile} {W : ℕ} {sec : Sec}
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    ∀ job ∈ jobsOf (mkCtx f sec) W, (runJob (mkCtx f sec) W job {}).bad = 0 := by
  intro job hjob
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hjob
  have hlt : j < (jobsOf (mkCtx f sec) W).length := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 hj
    exact h
  have hsz : numJobs f W sec = (jobsOf (mkCtx f sec) W).length := by
    unfold numJobs jobsArr
    simp
  have h1 := hjobs j (by rw [hsz]; exact hlt)
  unfold checkJob jobStats jobsArr at h1
  simp only [List.getElem?_toArray, hj] at h1
  exact beq_iff_eq.1 h1

theorem isEmpty_eq_of_length {l l' : List ℕ} (h : l.length = l'.length) :
    l.isEmpty = l'.isEmpty := by
  cases l <;> cases l' <;> simp at h ⊢

/-- The statement for arbitrary tables that pass `checkCtx`. -/
theorem sound_core {f : CodeFile} {sec : Sec} {c : Ctx} {W : ℕ} (hc : checkCtx f sec c = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0)
    (hjobs : ∀ job ∈ jobsOf c W, (runJob c W job {}).bad = 0) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsLogical v → W < wt v := by
  intro v hv
  by_contra hW
  have hWv : wt v ≤ W := Nat.le_of_not_lt hW
  have ht : Tabs c := Tabs.of_check hc
  -- a logical of least weight
  obtain ⟨x, hx⟩ := Sector.exists_isCostMin
    (C := Sector.ofChecks (checks f sec) (stabs f sec) comm) wt ⟨v, hv⟩
  have hxmin : (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x := hx
  have hadm := admissible_of_min hc comm x hxmin
  -- its root slice: the slice whose event is least at the root state
  have hAne : activeOf c (wordOf c x) ≠ [] := by
    intro h
    rw [h] at hadm
    simp [admissible] at hadm
  have hune : (rootState c (activeOf c (wordOf c x))).unf ≠ [] := by
    rw [rootState_unf]
    intro h
    exact hAne (List.map_eq_nil_iff.1 h)
  obtain ⟨ev, hev⟩ := exists_least (fun u => (wordOf c x u).length) _ hune
  have hevA : ev.id ∈ activeOf c (wordOf c x) := by
    have h1 := hev.1
    rw [rootState_unf] at h1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
    exact hu
  have hv0 : wordOf c x ev.id ≠ [] := (mem_activeOf.1 hevA).2
  -- translate it so that the root slice is in normal position
  obtain ⟨x', hx', hlen, hnorm⟩ : ∃ x' : Fin f.n → ZMod 2,
      (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsMinLogical x' ∧
      (∀ u, (wordOf c x' u).length = (wordOf c x u).length) ∧
      (c.shift = true → ∃ q r, wordOf c x' ev.id = q :: r ∧ q % c.M = 0) := by
    by_cases hsh : c.shift = true
    · obtain ⟨x', h1, h2, h3⟩ := exists_normal hc hsh comm x hxmin ev.id hv0
      exact ⟨x', h1, h2, fun _ => h3⟩
    · exact ⟨x, hxmin, fun _ => rfl, fun h => absurd h hsh⟩
  have hact : activeOf c (wordOf c x') = activeOf c (wordOf c x) := by
    unfold activeOf
    apply List.filter_congr
    intro u _
    rw [isEmpty_eq_of_length (hlen u)]
  have hwt : (fun u => (wordOf c x' u).length) = fun u => (wordOf c x u).length := funext hlen
  -- the translate has all the properties the search needs
  have hX : Target c W (wordOf c x') := by
    refine ⟨wordOf_sorted c x', wordOf_lt c x', wordOf_cells hc x' hx'.1.1, ?_, ?_, ?_⟩
    · rw [wordOf_weight hc x']
      exact le_trans (hx'.2 v hv) hWv
    · rw [hact]
      exact hadm
    · intro ev' hev' hsh
      rw [hact, hwt] at hev'
      have hid : ev'.id = ev.id := by
        have h1 := hev'.2 ev hev.1
        have h2 := hev.2 ev' hev'.1
        unfold ekey at h1 h2
        rw [Prod.Lex.toLex_le_toLex] at h1 h2
        dsimp only at h1 h2
        omega
      rw [hid]
      exact hnorm hsh
  -- the search reached it, and the span test accepted it: it is a stabilizer
  have hspan := search_complete ht hX hjobs
  have hmem := inSpan_sound hc _ hspan
  rw [vecOf_fullMask hc x'] at hmem
  exact hx'.1.2 hmem

/-- **Soundness of the checker.**  If the input test and every job of sector `sec` at cutoff
`W` return `true`, the sector has no nontrivial logical operator of weight `≤ W`. -/
theorem check08_sound (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput f = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) (check08_comm hin sec)).IsLogical v →
      W < wt v :=
  sound_core (checkCtx_of_input hin sec) (check08_comm hin sec) (jobs_of_checkJob hjobs)

/-- The same as an exclusion statement (`Sector.Excluded`). -/
theorem check08_excluded (f : CodeFile) (W : ℕ) (sec : Sec) (hin : checkInput f = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    (Sector.ofChecks (checks f sec) (stabs f sec) (check08_comm hin sec)).Excluded W :=
  check08_sound f W sec hin hjobs

end QEDVerify.Check08

/-! ## Axiom audit -/

#print axioms QEDVerify.Check08.check08_comm
#print axioms QEDVerify.Check08.check08_sound
#print axioms QEDVerify.Check08.check08_excluded
