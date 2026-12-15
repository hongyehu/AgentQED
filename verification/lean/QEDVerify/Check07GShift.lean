/-
Adapted for `check07g` (code25) from `Check07Shift.lean`: namespace
`QEDVerify.Check07.G`, `checkInput` -> `checkInputG` (`Check07GDef.lean`), `check07_` -> `check07g_`;
The text below is otherwise that of `Check07Shift.lean`.
-/
/-
Soundness of `check07`, part 2: the fibre shift as a group of symmetries, and the symmetries of
polygons given by sequences (`Code06.IsPolygon`): reversal, rotation, translation.
Ported from `Check06Shift.lean` without change (the column degree does not occur here).
-/
import QEDVerify.Check07GBase

namespace QEDVerify.Check07.G

open Finset QEDVerify QEDVerify.Code06

/-- The powers of the fibre shift, as permutations of the qubits. -/
def shiftG (f : CodeFile) (sec : Sec) : Set (Equiv.Perm (Fin f.n)) :=
  {σ | ∃ j : ℕ, ∀ q : Fin f.n, (σ q).val = (Code06.shift (mkCtx f sec).m)^[j] q.val}

/-! ### Arithmetic of the iterated shift -/

/-- Every power of the shift maps `{q < h}` to itself when the fibre length divides `h`. -/
private theorem iterate_shift_lt_iff {m h : ℕ} (hm : 0 < m) (hdvd : m ∣ h) (j q : ℕ) :
    (Code06.shift m)^[j] q < h ↔ q < h := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => rw [Function.iterate_succ_apply', shift_lt_iff hm hdvd, ih]

/-- A multiple of the fibre length many shifts is the identity. -/
private theorem iterate_shift_self {m : ℕ} (hm : 0 < m) (t q : ℕ) :
    (Code06.shift m)^[m * t] q = q := by
  rw [shift_iterate hm, Nat.add_mul_mod_self_left, Nat.div_add_mod']

private theorem iterate_shift_cancel {m : ℕ} (hm : 0 < m) {a b : ℕ} (t : ℕ)
    (hab : a + b = m * t) (q : ℕ) :
    (Code06.shift m)^[a] ((Code06.shift m)^[b] q) = q := by
  rw [← Function.iterate_add_apply, hab, iterate_shift_self hm]

private theorem unshiftQ_eq {m : ℕ} (hm : 0 < m) (q : ℕ) :
    unshiftQ m q = (Code06.shift m)^[m - 1] q := by
  rw [shift_iterate hm]
  rfl

private theorem unshiftQ_shift {m : ℕ} (hm : 0 < m) (q : ℕ) :
    unshiftQ m (Code06.shift m q) = q := by
  rw [unshiftQ_eq hm]
  exact iterate_shift_cancel hm (a := m - 1) (b := 1) 1 (by omega) q

/-- The `j`-fold shift as a permutation of `Fin N`, when the fibre length divides `N`. -/
private theorem exists_perm_iterate {N m : ℕ} (hm : 0 < m) (hdvd : m ∣ N) (j : ℕ) :
    ∃ σ : Equiv.Perm (Fin N), ∀ q : Fin N, (σ q).val = (Code06.shift m)^[j] q.val := by
  have hlt : ∀ (t : ℕ) (q : Fin N), (Code06.shift m)^[t] q.val < N := fun t q =>
    (iterate_shift_lt_iff hm hdvd t q.val).2 q.isLt
  have he : j * (m - 1) + j = m * j := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have he' : j + j * (m - 1) = m * j := by rw [Nat.add_comm, he]
  exact ⟨{ toFun := fun q => ⟨(Code06.shift m)^[j] q.val, hlt j q⟩
           invFun := fun q => ⟨(Code06.shift m)^[j * (m - 1)] q.val, hlt _ q⟩
           left_inv := fun q => Fin.ext (iterate_shift_cancel hm j he q.val)
           right_inv := fun q => Fin.ext (iterate_shift_cancel hm j he' q.val) },
    fun _ => rfl⟩

/-! ### The powers of the shift map the rows onto the rows -/

private theorem mapsRows_refl {Q : Type*} [Fintype Q] [DecidableEq Q] {κ : Type*}
    (H : κ → Finset Q) : MapsRows (Equiv.refl Q) H H := by
  have key : ∀ s : Finset Q, s = s.map (Equiv.refl Q).toEmbedding := by
    intro s
    ext q
    rw [Finset.mem_map_equiv]
    rfl
  exact ⟨fun k => ⟨k, key _⟩, fun i => ⟨i, key _⟩⟩

private theorem mapsRows_trans {Q : Type*} [Fintype Q] [DecidableEq Q] {κ : Type*}
    {H : κ → Finset Q} {σ τ : Equiv.Perm Q} (h1 : MapsRows σ H H) (h2 : MapsRows τ H H) :
    MapsRows (σ.trans τ) H H := by
  have key : ∀ s : Finset Q,
      (s.map σ.toEmbedding).map τ.toEmbedding = s.map (σ.trans τ).toEmbedding := by
    intro s
    ext q
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_map_equiv]
    rfl
  constructor
  · intro k
    obtain ⟨i, hi⟩ := h1.1 k
    obtain ⟨i', hi'⟩ := h2.1 i
    exact ⟨i', by rw [hi', hi, key]⟩
  · intro i
    obtain ⟨k, hk⟩ := h2.2 i
    obtain ⟨k', hk'⟩ := h1.2 k
    exact ⟨k', by rw [hk, hk', key]⟩

/-- If the members of `r'` are the images under `g` of the members of `r`, and `σ` acts as `g`
on the qubit numbers, the set of `r'` is the image of the set of `r`. -/
private theorem rowSet_map {N : ℕ} {g : ℕ → ℕ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ q, (σ q).val = g q.val) {r r' : List ℕ} (hr : ∀ x ∈ r, x < N)
    (h : ∀ x, x ∈ r' ↔ x ∈ r.map g) :
    rowSet N r' = (rowSet N r).map σ.toEmbedding := by
  ext q
  rw [Finset.mem_map_equiv, mem_rowSet, mem_rowSet, h, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have e : σ ⟨x, hr x hx⟩ = q := Fin.ext (by rw [hσ]; exact hxq)
    rw [← e, Equiv.symm_apply_apply]
    exact hx
  · intro hq
    refine ⟨_, hq, ?_⟩
    rw [← hσ, Equiv.apply_symm_apply]

private theorem mapsRows_shift_one {N m : ℕ} (hm : 0 < m) {L : List (List ℕ)}
    (hlt : ∀ r ∈ L, ∀ q ∈ r, q < N)
    (hs : ∀ r ∈ L, ∃ r' ∈ L, ∀ x, x ∈ r' ↔ x ∈ r.map (shiftQ m))
    (hu : ∀ r ∈ L, ∃ r' ∈ L, ∀ x, x ∈ r' ↔ x ∈ r.map (unshiftQ m))
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ q, (σ q).val = Code06.shift m q.val) :
    MapsRows σ (rowsOf N L) (rowsOf N L) := by
  have hσ' : ∀ q, (σ.symm q).val = unshiftQ m q.val := by
    intro q
    have h1 := hσ (σ.symm q)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, unshiftQ_shift hm]
  constructor
  · intro k
    obtain ⟨r', hr', h⟩ := hs _ (List.get_mem L k)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr'
    refine ⟨i, ?_⟩
    show rowSet N (L.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hi]
    exact rowSet_map (g := shiftQ m) hσ (hlt _ (List.get_mem L k)) h
  · intro i
    obtain ⟨r', hr', h⟩ := hu _ (List.get_mem L i)
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hr'
    refine ⟨k, ?_⟩
    show rowSet N (L.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hk, rowSet_map hσ' (hlt _ (List.get_mem L i)) h]
    exact (map_symm_map σ.symm _).symm

private theorem mapsRows_shift_iterate {N m : ℕ} (hm : 0 < m) (hdvd : m ∣ N)
    {L : List (List ℕ)} (hlt : ∀ r ∈ L, ∀ q ∈ r, q < N)
    (hs : ∀ r ∈ L, ∃ r' ∈ L, ∀ x, x ∈ r' ↔ x ∈ r.map (shiftQ m))
    (hu : ∀ r ∈ L, ∃ r' ∈ L, ∀ x, x ∈ r' ↔ x ∈ r.map (unshiftQ m)) :
    ∀ (j : ℕ) (σ : Equiv.Perm (Fin N)), (∀ q, (σ q).val = (Code06.shift m)^[j] q.val) →
      MapsRows σ (rowsOf N L) (rowsOf N L) := by
  intro j
  induction j with
  | zero =>
    intro σ hσ
    have e : σ = Equiv.refl _ := Equiv.ext fun q => Fin.ext (hσ q)
    rw [e]
    exact mapsRows_refl _
  | succ j ih =>
    intro σ hσ
    obtain ⟨σj, hσj⟩ := exists_perm_iterate (N := N) hm hdvd j
    obtain ⟨σ1, hσ1⟩ := exists_perm_iterate (N := N) hm hdvd 1
    have e : σ = σj.trans σ1 := by
      refine Equiv.ext fun q => Fin.ext ?_
      rw [hσ q, Function.iterate_succ_apply']
      show _ = (σ1 (σj q)).val
      rw [hσ1, hσj]
      rfl
    rw [e]
    exact mapsRows_trans (ih σj hσj) (mapsRows_shift_one hm hlt hs hu hσ1)

/-- Every power of the fibre shift maps the set of syndrome rows onto itself. -/
theorem shiftG_mapsRowsC {f : CodeFile} {sec : Sec} (hin : InputOK f sec)
    {σ : Equiv.Perm (Fin f.n)} (hσ : σ ∈ shiftG f sec) :
    MapsRows σ (rowsC f sec) (rowsC f sec) := by
  obtain ⟨j, hj⟩ := hσ
  exact mapsRows_shift_iterate hin.m_pos hin.m_dvd hin.row_lt hin.shiftC hin.unshiftC j σ hj

/-- Every power of the fibre shift maps the set of stabilizer rows onto itself. -/
theorem shiftG_mapsRowsS {f : CodeFile} {sec : Sec} (hin : InputOK f sec)
    {σ : Equiv.Perm (Fin f.n)} (hσ : σ ∈ shiftG f sec) :
    MapsRows σ (rowsS f sec) (rowsS f sec) := by
  obtain ⟨j, hj⟩ := hσ
  exact mapsRows_shift_iterate hin.m_pos hin.m_dvd hin.stab_lt hin.shiftS hin.unshiftS j σ hj

private theorem two_le_card_rowSet {N : ℕ} {l : List ℕ} (hlt : ∀ q ∈ l, q < N) (hnd : l.Nodup)
    (h2 : 2 ≤ l.length) : 2 ≤ (rowSet N l).card := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h2
  · simp at h2
  · have ha : a < N := hlt a (by simp)
    have hb : b < N := hlt b (by simp)
    have hab : a ≠ b := by
      intro e
      subst e
      simp at hnd
    refine Finset.one_lt_card.2 ⟨⟨a, ha⟩, by simp, ⟨b, hb⟩, by simp, ?_⟩
    intro e
    exact hab (congrArg Fin.val e)

/-! ### The group -/

theorem refl_mem_shiftG (f : CodeFile) (sec : Sec) : Equiv.refl (Fin f.n) ∈ shiftG f sec :=
  ⟨0, fun _ => rfl⟩

theorem shiftG_trans {f : CodeFile} {sec : Sec} {σ τ : Equiv.Perm (Fin f.n)}
    (hσ : σ ∈ shiftG f sec) (hτ : τ ∈ shiftG f sec) : σ.trans τ ∈ shiftG f sec := by
  obtain ⟨j, hj⟩ := hσ
  obtain ⟨k, hk⟩ := hτ
  refine ⟨k + j, fun q => ?_⟩
  rw [Function.iterate_add_apply, ← hj q, ← hk (σ q)]
  rfl

/-- Every power of the shift is in the group. -/
theorem exists_shiftG {f : CodeFile} {sec : Sec} (hin : InputOK f sec) (j : ℕ) :
    ∃ σ ∈ shiftG f sec, ∀ q : Fin f.n, (σ q).val = (Code06.shift (mkCtx f sec).m)^[j] q.val := by
  obtain ⟨σ, hσ⟩ := exists_perm_iterate (N := f.n) hin.m_pos hin.m_dvd j
  exact ⟨σ, ⟨j, hσ⟩, hσ⟩

theorem shiftG_isAut {f : CodeFile} {sec : Sec} (hin : InputOK f sec) :
    ∀ σ ∈ shiftG f sec, (sectorOf f sec hin.comm).IsAut σ := by
  intro σ hσ
  exact isAut_of_mapsRows (rowsC f sec) (rowsS f sec) hin.comm σ (shiftG_mapsRowsC hin hσ)
    (shiftG_mapsRowsS hin hσ)

theorem shiftG_blockWt {f : CodeFile} {sec : Sec} (hin : InputOK f sec) :
    ∀ σ ∈ shiftG f sec, ∀ x : Fin f.n → ZMod 2,
      Sector.blockWt (halfSet f) (permute σ x) = Sector.blockWt (halfSet f) x := by
  rintro σ ⟨j, hj⟩ x
  refine blockWt_permute (fun q => ?_) x
  simp only [halfSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hj q]
  exact iterate_shift_lt_iff hin.m_pos hin.m_dvd_half j q.val

theorem shiftG_permutesRows {f : CodeFile} {sec : Sec} (hin : InputOK f sec) :
    ∀ σ ∈ shiftG f sec, PermutesRows (rowsC f sec) σ := by
  intro σ hσ
  have h2 : ∀ i, 2 ≤ (rowsC f sec i).card := by
    intro i
    have hmem := List.get_mem (checks f sec) i
    exact two_le_card_rowSet (hin.row_lt _ hmem) (hin.row_nodup _ hmem) (hin.row_two _ hmem)
  exact permutesRows_of_mapsRows (rows_injective_of_squareFree hin.squareFree h2)
    (shiftG_mapsRowsC hin hσ)

section Polygons

-- the statements keep the instance arguments of the section (as in `Code06.lean`)
set_option linter.unusedSectionVars false

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {ι : Type*}

/-- A polygon read in the other direction from the same qubit is a polygon. -/
theorem isPolygon_reverse {rows : ι → Finset Q} {k : ℕ} {q : ℕ → Q} {c : ℕ → ι}
    (h : IsPolygon rows k q c) : ∃ c', IsPolygon rows k (fun j => q ((k - j) % k)) c' := by
  have hk := h.three
  have hk0 : 0 < k := by omega
  -- the reversed index `(k - j) % k`, and the successor `(j + 1) % k`
  have hA : ∀ j, j < k → (j = 0 ∧ (k - j) % k = 0) ∨ (0 < j ∧ (k - j) % k = k - j) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · left
      subst h0
      exact ⟨rfl, by rw [Nat.sub_zero, Nat.mod_self]⟩
    · right
      exact ⟨h0, Nat.mod_eq_of_lt (by omega)⟩
  have hB : ∀ j, j < k →
      (j + 1 = k ∧ (j + 1) % k = 0) ∨ (j + 1 < k ∧ (j + 1) % k = j + 1) := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) k with h1 | h1
    · right
      exact ⟨h1, Nat.mod_eq_of_lt h1⟩
    · left
      have e : j + 1 = k := by omega
      exact ⟨e, by rw [e, Nat.mod_self]⟩
  have hAlt : ∀ j, (k - j) % k < k := fun j => Nat.mod_lt _ hk0
  refine ⟨fun j => c (k - 1 - j), ⟨hk, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi j hj hq
    have e : (k - i) % k = (k - j) % k := h.inj _ (hAlt i) _ (hAlt j) hq
    have hAi := hA i hi
    have hAj := hA j hj
    omega
  · intro i hi j hj hc
    have e : k - 1 - i = k - 1 - j := h.rows_inj _ (by omega) _ (by omega) hc
    omega
  · intro j hj
    have e := h.mem_right (k - 1 - j) (by omega)
    have e2 : k - 1 - j + 1 = k - j := by omega
    rw [e2] at e
    exact e
  · intro j hj
    have e := h.mem_left (k - 1 - j) (by omega)
    have e2 : (k - (j + 1) % k) % k = k - 1 - j := by
      have hBj := hB j hj
      have hAj := hA ((j + 1) % k) (Nat.mod_lt _ hk0)
      omega
    show q ((k - (j + 1) % k) % k) ∈ rows (c (k - 1 - j))
    rw [e2]
    exact e
  · intro r i hi j hj hij hqi hqj
    have hAi := hA i hi
    have hAj := hA j hj
    have hBi := hB i hi
    have hBj := hB j hj
    have hBAi := hB _ (hAlt i)
    have hBAj := hB _ (hAlt j)
    have hne : (k - i) % k ≠ (k - j) % k := by omega
    rcases h.only r _ (hAlt i) _ (hAlt j) hne hqi hqj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have e : (k - i) % k = k - 1 - j := by omega
      exact ⟨by rw [h1, e], by omega⟩
    · left
      have e : (k - j) % k = k - 1 - i := by omega
      exact ⟨by rw [h1, e], by omega⟩

/-- A polygon read from its `i`-th qubit and moved by a symmetry of the rows is a polygon. -/
theorem isPolygon_rot_map {rows : ι → Finset Q} {σ : Equiv.Perm Q} (hσ : PermutesRows rows σ)
    {k : ℕ} {q : ℕ → Q} {c : ℕ → ι} (h : IsPolygon rows k q c) (i : ℕ) :
    ∃ c', IsPolygon rows k (fun j => σ (q ((i + j) % k))) c' := by
  obtain ⟨τ, hτ⟩ := hσ
  have hk := h.three
  have hk0 : 0 < k := by omega
  have hlt : ∀ j, (i + j) % k < k := fun j => Nat.mod_lt _ hk0
  have hinj : ∀ a, a < k → ∀ b, b < k → (i + a) % k = (i + b) % k → a = b := by
    intro a ha b hb hab
    have h1 : a ≡ b [MOD k] := Nat.ModEq.add_left_cancel' i hab
    have h2 : a % k = b % k := h1
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have hstep : ∀ j, (i + (j + 1) % k) % k = ((i + j) % k + 1) % k := by
    intro j
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨fun j => τ (c ((i + j) % k)), ⟨hk, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha b hb hq
    exact hinj a ha b hb (h.inj _ (hlt a) _ (hlt b) (σ.injective hq))
  · intro a ha b hb hc
    exact hinj a ha b hb (h.rows_inj _ (hlt a) _ (hlt b) (τ.injective hc))
  · intro j hj
    exact (hτ _ _).2 (h.mem_left _ (hlt j))
  · intro j hj
    show σ (q ((i + (j + 1) % k) % k)) ∈ rows (τ (c ((i + j) % k)))
    rw [hstep]
    exact (hτ _ _).2 (h.mem_right _ (hlt j))
  · intro r a ha b hb hab hqa hqb
    have hqa' : q ((i + a) % k) ∈ rows (τ.symm r) := by
      rw [← hτ, Equiv.apply_symm_apply]
      exact hqa
    have hqb' : q ((i + b) % k) ∈ rows (τ.symm r) := by
      rw [← hτ, Equiv.apply_symm_apply]
      exact hqb
    have hne : (i + a) % k ≠ (i + b) % k := fun e => hab (hinj a ha b hb e)
    rcases h.only _ _ (hlt a) _ (hlt b) hne hqa' hqb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨(Equiv.symm_apply_eq τ).1 h1, hinj b hb _ (Nat.mod_lt _ hk0) ?_⟩
      rw [hstep]
      exact h2
    · right
      refine ⟨(Equiv.symm_apply_eq τ).1 h1, hinj a ha _ (Nat.mod_lt _ hk0) ?_⟩
      rw [hstep]
      exact h2

end Polygons

end QEDVerify.Check07.G

#print axioms QEDVerify.Check07.G.shiftG_mapsRowsC
#print axioms QEDVerify.Check07.G.shiftG_mapsRowsS
#print axioms QEDVerify.Check07.G.refl_mem_shiftG
#print axioms QEDVerify.Check07.G.shiftG_trans
#print axioms QEDVerify.Check07.G.exists_shiftG
#print axioms QEDVerify.Check07.G.shiftG_isAut
#print axioms QEDVerify.Check07.G.shiftG_blockWt
#print axioms QEDVerify.Check07.G.shiftG_permutesRows
#print axioms QEDVerify.Check07.G.isPolygon_reverse
#print axioms QEDVerify.Check07.G.isPolygon_rot_map
