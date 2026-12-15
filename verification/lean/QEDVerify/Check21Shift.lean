/-
Check21: the shift is a symmetry of the sector and rotates the primary rows.
-/
import QEDVerify.Check21BlockSound
import QEDVerify.Code24

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29

variable {f : CodeFile} {sec : Sec}

theorem shiftOK_parts (h : shiftOK (mkPrep f sec) = true) :
    permOK (mkPrep f sec) = true ∧
    rowsMapOK (mkPrep f sec).sh (mkPrep f sec).shInv (hRows f sec) (mkPrep f sec).rsucc = true ∧
    rowsMapOK (mkPrep f sec).sh (mkPrep f sec).shInv (sRows f sec) (mkPrep f sec).ssucc = true ∧
    ∀ t, t < (mkPrep f sec).P → (mkPrep f sec).rsucc.getD t 0 = (t + 1) % (mkPrep f sec).P := by
  unfold shiftOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun t ht => beq_iff_eq.1 (allR_iff.1 h4 t ht)⟩

theorem perm_facts (h : permOK (mkPrep f sec) = true) : ∀ q, q < f.n →
    (mkPrep f sec).sh.getD q 0 < f.n ∧ (mkPrep f sec).shInv.getD q 0 < f.n ∧
    (mkPrep f sec).shInv.getD ((mkPrep f sec).sh.getD q 0) 0 = q ∧
    (mkPrep f sec).sh.getD ((mkPrep f sec).shInv.getD q 0) 0 = q := by
  intro q hq
  have h1 := allR_iff.1 h q hq
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h1
  exact ⟨of_decide_eq_true h2, of_decide_eq_true h3, beq_iff_eq.1 h4, beq_iff_eq.1 h5⟩

/-- The shift as a permutation of the qubits. -/
def shiftPerm (h : permOK (mkPrep f sec) = true) : Equiv.Perm (Fin f.n) where
  toFun q := ⟨(mkPrep f sec).sh.getD q.val 0, (perm_facts h q.val q.isLt).1⟩
  invFun q := ⟨(mkPrep f sec).shInv.getD q.val 0, (perm_facts h q.val q.isLt).2.1⟩
  left_inv q := Fin.ext (perm_facts h q.val q.isLt).2.2.1
  right_inv q := Fin.ext (perm_facts h q.val q.isLt).2.2.2

theorem rowsMap_parts {sh shInv : Array ℕ} {rows : List (List ℕ)} {succ : Array ℕ}
    (h : rowsMapOK sh shInv rows succ = true) :
    (∀ i, i < rows.length → succ.getD i 0 < rows.length ∧
      (∀ q ∈ rowAt rows i, sh.getD q 0 ∈ rowAt rows (succ.getD i 0)) ∧
      (∀ q ∈ rowAt rows (succ.getD i 0), shInv.getD q 0 ∈ rowAt rows i)) ∧
    (∀ i, i < rows.length → ∃ k, k < rows.length ∧ succ.getD k 0 = i) := by
  unfold rowsMapOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h3 := allR_iff.1 h1 i hi
    simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    exact ⟨of_decide_eq_true h4,
      fun q hq => List.contains_iff_mem.1 (List.all_eq_true.1 h5 q hq),
      fun q hq => List.contains_iff_mem.1 (List.all_eq_true.1 h6 q hq)⟩
  · have h3 := allR_iff.1 h2 i hi
    obtain ⟨k, hk, hk'⟩ := List.any_eq_true.1 h3
    exact ⟨k, List.mem_range.1 hk, beq_iff_eq.1 hk'⟩

theorem get_eq_rowAt (R : List (List ℕ)) (i : Fin R.length) : R.get i = rowAt R i.val := by
  unfold rowAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  rfl

/-- Row `succ i` is the image of row `i`. -/
theorem rowSet_succ (h : permOK (mkPrep f sec) = true) {rows : List (List ℕ)} {succ : Array ℕ}
    (hm : rowsMapOK (mkPrep f sec).sh (mkPrep f sec).shInv rows succ = true) {i : ℕ}
    (hi : i < rows.length) :
    rowSet f.n (rowAt rows (succ.getD i 0)) = (rowSet f.n (rowAt rows i)).map (shiftPerm h).toEmbedding := by
  obtain ⟨h1, -⟩ := rowsMap_parts hm
  obtain ⟨-, h2, h3⟩ := h1 i hi
  ext q
  rw [Finset.mem_map_equiv, mem_rowSet, mem_rowSet]
  show q.val ∈ rowAt rows (succ.getD i 0) ↔ (mkPrep f sec).shInv.getD q.val 0 ∈ rowAt rows i
  constructor
  · exact h3 q.val
  · intro hq
    have := h2 _ hq
    rwa [(perm_facts h q.val q.isLt).2.2.2] at this

theorem mapsRows_of {rows : List (List ℕ)} {succ : Array ℕ} (h : permOK (mkPrep f sec) = true)
    (hm : rowsMapOK (mkPrep f sec).sh (mkPrep f sec).shInv rows succ = true) :
    Code06.MapsRows (shiftPerm h) (fun i : Fin rows.length => rowSet f.n (rows.get i))
      (fun i : Fin rows.length => rowSet f.n (rows.get i)) := by
  obtain ⟨h1, h2⟩ := rowsMap_parts hm
  constructor
  · intro k
    refine ⟨⟨succ.getD k.val 0, (h1 k.val k.isLt).1⟩, ?_⟩
    show rowSet f.n (rows.get _) = (rowSet f.n (rows.get k)).map _
    rw [get_eq_rowAt, get_eq_rowAt]
    exact rowSet_succ h hm k.isLt
  · intro i
    obtain ⟨k, hk, hki⟩ := h2 i.val i.isLt
    refine ⟨⟨k, hk⟩, ?_⟩
    show rowSet f.n (rows.get i) = (rowSet f.n (rows.get ⟨k, hk⟩)).map _
    rw [get_eq_rowAt, get_eq_rowAt]
    simp only []
    rw [← rowSet_succ h hm hk, hki]

/-- The shift is a symmetry of the sector. -/
theorem shift_isAut (hin : checkInput f sec = true)
    (comm : ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0) :
    ∃ σ : Equiv.Perm (Fin f.n), (Sector.ofChecks (checks f sec) (stabs f sec) comm).IsAut σ ∧
      ∀ t, t < (mkPrep f sec).P →
        rowSet f.n (rowAt (hRows f sec) ((t + 1) % (mkPrep f sec).P)) =
          (rowSet f.n (rowAt (hRows f sec) t)).map σ.toEmbedding := by
  obtain ⟨-, -, hprim, hshift, -, -⟩ := checkInput_parts hin
  obtain ⟨hperm, hR, hS, hrot⟩ := shiftOK_parts hshift
  obtain ⟨-, hPR, -, -⟩ := prim_facts hprim
  refine ⟨shiftPerm hperm, Code06.isAut_of_mapsRows _ _ comm _ (mapsRows_of hperm hR)
    (mapsRows_of hperm hS), fun t ht => ?_⟩
  rw [← hrot t ht]
  exact rowSet_succ hperm hR (by omega)

theorem isAut_symm {Q : Type*} [Fintype Q] [DecidableEq Q] {C : Sector Q} {σ : Equiv.Perm Q}
    (h : C.IsAut σ) : C.IsAut σ.symm := by
  constructor
  · intro v
    have := h.K (permute σ.symm v)
    rw [permute_permute_symm] at this
    exact this.symm
  · intro v
    have := h.S (permute σ.symm v)
    rw [permute_permute_symm] at this
    exact this.symm

/-- The powers of the shift rotate the primary rows. -/
theorem rot_pow {Q : Type*} [Fintype Q] [DecidableEq Q] {P : ℕ} (hP : 0 < P)
    {prim : ℕ → Finset Q} {σ : Equiv.Perm Q}
    (h : ∀ t, t < P → prim ((t + 1) % P) = (prim t).map σ.toEmbedding) :
    ∀ j t, t < P → prim ((t + j) % P) = (prim t).map (σ ^ j).toEmbedding := by
  intro j
  induction j with
  | zero =>
    intro t ht
    rw [Nat.add_zero, Nat.mod_eq_of_lt ht, pow_zero]
    ext q
    rw [Finset.mem_map_equiv]
    rfl
  | succ j ih =>
    intro t ht
    have h1 := h ((t + j) % P) (Nat.mod_lt _ hP)
    rw [show ((t + j) % P + 1) % P = (t + (j + 1)) % P by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]] at h1
    rw [h1, ih t ht, pow_succ', Finset.map_map]
    rfl

end QEDVerify.Check21
