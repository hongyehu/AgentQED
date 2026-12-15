/-
Sector exchange for the short-polygon checkers: if `exchangeOK f = true`, an exclusion proved for
the Z sector of the file (syndrome rows `hx`, stabilizers `hz`) holds for the X sector.

The statement does not refer to a checker generation: it takes "no Z logical operator of weight at
most `W`" as a hypothesis, so it can be combined with `Check06.check06_sound_parts` (code14–16)
or with `check06v2_sound_parts` (`check06v2_exchange`, `check06v2_distance_exchange` below).
The rule is `Code06.excluded_of_row_exchange` (C6-R4); what is new here is that its hypotheses —
a permutation of the qubits that maps each row set onto the other — are derived from a test on
the file instead of being assumed.

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check06v2ExchDef
import QEDVerify.Check06v2Sound

namespace QEDVerify.Check06v2

open Finset QEDVerify QEDVerify.Code06 QEDVerify.Check06

/-- An involution of `{0, …, N − 1}` given on the numbers is a permutation of `Fin N`. -/
theorem exists_perm_of_invol {N : ℕ} {g : ℕ → ℕ} (h : involOK N g = true) :
    ∃ σ : Equiv.Perm (Fin N), ∀ q : Fin N, (σ q).val = g q.val := by
  rw [involOK, List.all_eq_true] at h
  have hlt : ∀ q : Fin N, g q.val < N := fun q => by
    have h1 := h q.val (List.mem_range.2 q.isLt)
    rw [Bool.and_eq_true] at h1
    exact of_decide_eq_true h1.1
  have hinv : ∀ q : Fin N, g (g q.val) = q.val := fun q => by
    have h1 := h q.val (List.mem_range.2 q.isLt)
    rw [Bool.and_eq_true] at h1
    exact beq_iff_eq.1 h1.2
  exact ⟨{ toFun := fun q => ⟨g q.val, hlt q⟩
           invFun := fun q => ⟨g q.val, hlt q⟩
           left_inv := fun q => Fin.ext (hinv q)
           right_inv := fun q => Fin.ext (hinv q) }, fun _ => rfl⟩

/-- What `rowsOnto` tests, for a permutation that acts as `g` on the qubit numbers. -/
theorem mapsRows_of_onto {N : ℕ} {L L' : List (List ℕ)} {g : ℕ → ℕ}
    (hlt : ∀ r ∈ L, ∀ q ∈ r, q < N) (h : rowsOnto L L' g = true)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ q, (σ q).val = g q.val) :
    MapsRows σ (rowsOf N L) (rowsOf N L') := by
  rw [rowsOnto, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have spec : ∀ r r2 : List ℕ, sameSet r2 (r.map g) = true → ∀ x, x ∈ r2 ↔ x ∈ r.map g := by
    intro r r2 hs x
    rw [sameSet, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hs
    exact ⟨fun hx => List.contains_iff_mem.1 (hs.1 x hx),
      fun hx => List.contains_iff_mem.1 (hs.2 x hx)⟩
  constructor
  · intro k
    obtain ⟨r2, hr2, hs⟩ := List.any_eq_true.1 (h1 _ (List.get_mem L k))
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr2
    refine ⟨i, ?_⟩
    show rowSet N (L'.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hi]
    exact rowSet_map hσ (hlt _ (List.get_mem L k)) (spec _ _ hs)
  · intro i
    obtain ⟨r, hr, hs⟩ := List.any_eq_true.1 (h2 _ (List.get_mem L' i))
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hr
    refine ⟨k, ?_⟩
    show rowSet N (L'.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hk]
    exact rowSet_map hσ (hlt _ hr) (spec _ _ hs)

/-- **Sector exchange from a test on the file.**  If `exchangeOK f = true`, "no Z-type logical
operator of weight at most `W`" implies "no X-type logical operator of weight at most `W`". -/
theorem exchange_sound (f : CodeFile) (W : ℕ) (hex : exchangeOK f = true)
    (commZ : ∀ i k, parityOn (rowsC f Sec.Z i) (indicator (rowsS f Sec.Z k)) = 0)
    (commX : ∀ i k, parityOn (rowsC f Sec.X i) (indicator (rowsS f Sec.X k)) = 0)
    (h : ∀ v, (Sector.ofChecks (rowsC f Sec.Z) (rowsS f Sec.Z) commZ).IsLogical v → W < wt v) :
    ∀ v, (Sector.ofChecks (rowsC f Sec.X) (rowsS f Sec.X) commX).IsLogical v → W < wt v := by
  unfold exchangeOK exchangeOKg at hex
  simp only [Bool.and_eq_true] at hex
  obtain ⟨⟨⟨⟨hinv, hwx⟩, hwz⟩, h1⟩, h2⟩ := hex
  obtain ⟨π, hπ⟩ := exists_perm_of_invol hinv
  have m1 : MapsRows π (rowsC f Sec.Z) (rowsS f Sec.Z) := mapsRows_of_onto (rowsWF_lt hwx) h1 hπ
  have m2 : MapsRows π (rowsS f Sec.Z) (rowsC f Sec.Z) := mapsRows_of_onto (rowsWF_lt hwz) h2 hπ
  exact excluded_of_row_exchange (rowsC f Sec.Z) (rowsS f Sec.Z) commZ π m1 m2 h

/-- Generation 2, sector Z run, bound for sector X. -/
theorem check06v2_exchange (f : CodeFile) (W D : ℕ)
    (hinZ : checkInput2 f Sec.Z = true) (hinX : checkInput2 f Sec.X = true)
    (hex : exchangeOK f = true)
    (hjobs : ∀ j, j < numJobs f W D Sec.Z → JobParts2 f W D Sec.Z j) :
    ∀ v, (Sector.ofChecks (rowsC f Sec.X) (rowsS f Sec.X)
      (comm_of_checkInput2 f Sec.X hinX)).IsLogical v → W < wt v :=
  exchange_sound f W hex (comm_of_checkInput2 f Sec.Z hinZ) (comm_of_checkInput2 f Sec.X hinX)
    (check06v2_sound_parts f W D Sec.Z hinZ hjobs)

/-- Generation 2, sector Z run at an even cutoff, distance bound for sector X. -/
theorem check06v2_distance_exchange (f : CodeFile) (W D : ℕ) (hW : Even W)
    (hinZ : checkInput2 f Sec.Z = true) (hinX : checkInput2 f Sec.X = true)
    (hex : exchangeOK f = true)
    (hjobs : ∀ j, j < numJobs f W D Sec.Z → JobParts2 f W D Sec.Z j) :
    ∀ v, (Sector.ofChecks (rowsC f Sec.X) (rowsS f Sec.X)
      (comm_of_checkInput2 f Sec.X hinX)).IsLogical v → W + 2 ≤ wt v := by
  intro v hv
  have h1 := check06v2_exchange f W D hinZ hinX hex hjobs v hv
  have h2 := check06v2_even f Sec.X hinX v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

/-- Generation 1 (code14–16), sector Z run at an even cutoff, distance bound for sector X. -/
theorem check06_distance_exchange (f : CodeFile) (W D : ℕ) (hW : Even W)
    (hinZ : checkInput f Sec.Z = true) (hinX : checkInput f Sec.X = true)
    (hex : exchangeOK f = true)
    (hjobs : ∀ j, j < numJobs f W D Sec.Z → JobParts f W D Sec.Z j) :
    ∀ v, (Sector.ofChecks (rowsC f Sec.X) (rowsS f Sec.X)
      (comm_of_checkInput f Sec.X hinX)).IsLogical v → W + 2 ≤ wt v := by
  intro v hv
  have h1 := exchange_sound f W hex (comm_of_checkInput f Sec.Z hinZ)
    (comm_of_checkInput f Sec.X hinX) (check06_sound_parts f W D Sec.Z hinZ hjobs) v hv
  have h2 := check06_even f Sec.X hinX v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify.Check06v2

/-! ### Axiom audit (only `propext`, `Classical.choice`, `Quot.sound` may appear) -/

#print axioms QEDVerify.Check06v2.exchange_sound
#print axioms QEDVerify.Check06v2.check06v2_exchange
#print axioms QEDVerify.Check06v2.check06v2_distance_exchange
#print axioms QEDVerify.Check06v2.check06_distance_exchange
