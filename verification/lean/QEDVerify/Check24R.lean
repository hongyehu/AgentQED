/-
`check24` on a relabelled file (code24): the bound moves from the relabelled file to the original.

* `relabel_maps`: if `relabelOK f hx' hz' pi = true` (and the entries of the rows of both files
  are qubit numbers), `x ↦ pi[x]` is a permutation `π` of `Fin f.n` that carries the rows of
  `hx'` onto the rows of `f.hx` and the rows of `hz'` onto those of `f.hz` (`Code06.MapsRows`).
* `check24_relabel`: if `checkInput` accepts the original file `f` and the relabelled file
  `f' = ⟨f.n, hx', hz'⟩` for the sector, `relabelOK f hx' hz' pi = true`, and the jobs of
  `check24` on `f'` are all `true` (`JobPartsW`), then every logical operator of the sector of
  `f` has weight greater than `W`.
* `check24_relabel_distance`: for even `W`, weight at least `W + 2`.

The transfer is `Sector.Excluded.of_exchange` (Symmetry.lean) with the permutation `π`: a
permutation of the qubits that maps check rows onto check rows and stabilizer rows onto
stabilizer rows maps logical operators to logical operators of the same weight.  The lemmas
`rowSet_image`, `rowsInto_spec`, `mapsRows_of_rowsInto` are those of `Check07Input.lean`, restated
for the row sets of `Check06Base.lean`.

No `sorry`; the axioms are listed at the end of the file.
-/
import QEDVerify.Check24RDef
import QEDVerify.Check24Sound

namespace QEDVerify.Check24

open Finset QEDVerify QEDVerify.Code06 QEDVerify.Check06

/-- If the members of `r'` are the images under `g` of the members of `r`, and `σ` acts as `g`
on the qubit numbers, the set of `r'` is the image of the set of `r`. -/
theorem rowSet_image {N : ℕ} {g : ℕ → ℕ} {σ : Equiv.Perm (Fin N)}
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

/-- What `rowsInto` tests. -/
theorem rowsInto_spec {A B : List (List ℕ)} {g : ℕ → ℕ} (h : rowsInto A B g = true) :
    ∀ r ∈ A, ∃ r' ∈ B, ∀ x, x ∈ r' ↔ x ∈ r.map g := by
  intro r hr
  obtain ⟨r', hr', hs⟩ := List.any_eq_true.1 (List.all_eq_true.1 h r hr)
  refine ⟨r', hr', fun x => ?_⟩
  rw [sameSet, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hs
  exact ⟨fun hx => List.contains_iff_mem.1 (hs.1 x hx),
    fun hx => List.contains_iff_mem.1 (hs.2 x hx)⟩

/-- A permutation `σ` acting as `g` on the qubit numbers, with inverse acting as `h`, maps the
rows of `L` onto the rows of `L'` if `g` maps every row of `L` to a row of `L'` and `h` every row
of `L'` to a row of `L`. -/
theorem mapsRows_of_rowsInto {N : ℕ} {L L' : List (List ℕ)} {g h : ℕ → ℕ}
    (hL' : ∀ r ∈ L', ∀ q ∈ r, q < N) (hL : ∀ r ∈ L, ∀ q ∈ r, q < N)
    (h1 : rowsInto L L' g = true) (h2 : rowsInto L' L h = true)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ q, (σ q).val = g q.val)
    (hσ' : ∀ q, (σ.symm q).val = h q.val) :
    MapsRows σ (rowsOf N L) (rowsOf N L') := by
  constructor
  · intro k
    obtain ⟨r', hr', hs⟩ := rowsInto_spec h1 _ (List.get_mem L k)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr'
    refine ⟨i, ?_⟩
    show rowSet N (L'.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hi]
    exact rowSet_image hσ (hL _ (List.get_mem L k)) hs
  · intro i
    obtain ⟨r', hr', hs⟩ := rowsInto_spec h2 _ (List.get_mem L' i)
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hr'
    refine ⟨k, ?_⟩
    show rowSet N (L'.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hk, rowSet_image hσ' (hL' _ (List.get_mem L' i)) hs]
    exact (map_symm_map σ.symm _).symm

/-- **The relabelling from a test on the files.** -/
theorem relabel_maps (f : CodeFile) (hx' hz' : List (List ℕ)) (pi : List ℕ)
    (h : relabelOK f hx' hz' pi = true)
    (hx : ∀ r ∈ f.hx, ∀ q ∈ r, q < f.n) (hz : ∀ r ∈ f.hz, ∀ q ∈ r, q < f.n)
    (hx'lt : ∀ r ∈ hx', ∀ q ∈ r, q < f.n) (hz'lt : ∀ r ∈ hz', ∀ q ∈ r, q < f.n) :
    ∃ π : Equiv.Perm (Fin f.n),
      MapsRows π (rowsOf f.n hx') (rowsOf f.n f.hx) ∧
      MapsRows π (rowsOf f.n hz') (rowsOf f.n f.hz) := by
  simp only [relabelOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlen, hlt⟩, hlen'⟩, hlt'⟩, hinv⟩, hxg⟩, hxh⟩, hzg⟩, hzh⟩ := h
  rw [List.all_eq_true] at hlt hlt' hinv
  have hg : ∀ x, x < f.n → pi.getD x 0 < f.n := by
    intro x hx''
    have hx3 : x < pi.length := by rw [hlen]; exact hx''
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx3, Option.getD_some]
    exact of_decide_eq_true (hlt _ (List.getElem_mem hx3))
  have hh : ∀ y, y < f.n → (invList f.n pi).getD y 0 < f.n := by
    intro y hy
    have hy' : y < (invList f.n pi).length := by rw [hlen']; exact hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy', Option.getD_some]
    exact of_decide_eq_true (hlt' _ (List.getElem_mem hy'))
  have hhg : ∀ x, x < f.n → (invList f.n pi).getD (pi.getD x 0) 0 = x := by
    intro x hx''
    have h1 := hinv x (List.mem_range.2 hx'')
    rw [Bool.and_eq_true] at h1
    exact beq_iff_eq.1 h1.1
  have hgh : ∀ y, y < f.n → pi.getD ((invList f.n pi).getD y 0) 0 = y := by
    intro y hy
    have h1 := hinv y (List.mem_range.2 hy)
    rw [Bool.and_eq_true] at h1
    exact beq_iff_eq.1 h1.2
  let π : Equiv.Perm (Fin f.n) :=
    { toFun := fun q => ⟨pi.getD q.val 0, hg q.val q.isLt⟩
      invFun := fun q => ⟨(invList f.n pi).getD q.val 0, hh q.val q.isLt⟩
      left_inv := fun q => Fin.ext (hhg q.val q.isLt)
      right_inv := fun q => Fin.ext (hgh q.val q.isLt) }
  have hπ : ∀ q, (π q).val = pi.getD q.val 0 := fun _ => rfl
  have hπ' : ∀ q, (π.symm q).val = (invList f.n pi).getD q.val 0 := fun _ => rfl
  exact ⟨π, mapsRows_of_rowsInto hx hx'lt hxg hxh hπ hπ',
    mapsRows_of_rowsInto hz hz'lt hzg hzh hπ hπ'⟩

/-- **Soundness of `check24` through a relabelling.**  `checkInput` accepts the original file
`f` and the relabelled file `⟨f.n, hx', hz'⟩` (for the sector), `relabelOK` accepts the
relabelling `pi`, and all jobs of `check24` on the relabelled file are `true`: then the sector of
the original file has no logical operator of weight at most `W`. -/
theorem check24_relabel (f : CodeFile) (hx' hz' : List (List ℕ)) (pi : List ℕ) (W D : ℕ)
    (sec : Sec) (hin : checkInput f sec = true)
    (hin' : checkInput ⟨f.n, hx', hz'⟩ sec = true)
    (hrel : relabelOK f hx' hz' pi = true)
    (hjobs : ∀ j, j < numJobs ⟨f.n, hx', hz'⟩ W D sec → JobPartsW ⟨f.n, hx', hz'⟩ W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W < wt v := by
  have hI := inputOK_of_checkInput f sec hin
  have hI' := inputOK_of_checkInput ⟨f.n, hx', hz'⟩ sec hin'
  have h' := check24_sound_parts ⟨f.n, hx', hz'⟩ W D sec hin' hjobs
  cases sec with
  | Z =>
    have hz : ∀ r ∈ f.hz, ∀ q ∈ r, q < f.n := hI.stab_lt
    have hx : ∀ r ∈ f.hx, ∀ q ∈ r, q < f.n := hI.row_lt
    have hzl : ∀ r ∈ hz', ∀ q ∈ r, q < f.n := hI'.stab_lt
    have hxl : ∀ r ∈ hx', ∀ q ∈ r, q < f.n := hI'.row_lt
    obtain ⟨π, hmx, hmz⟩ := relabel_maps f hx' hz' pi hrel hx hz hxl hzl
    exact Sector.Excluded.of_exchange π (fun v => permute_mem_kerOf_iff hmx v)
      (fun v => permute_mem_rowSpace_iff hmz v) h'
  | X =>
    have hz : ∀ r ∈ f.hz, ∀ q ∈ r, q < f.n := hI.row_lt
    have hx : ∀ r ∈ f.hx, ∀ q ∈ r, q < f.n := hI.stab_lt
    have hzl : ∀ r ∈ hz', ∀ q ∈ r, q < f.n := hI'.row_lt
    have hxl : ∀ r ∈ hx', ∀ q ∈ r, q < f.n := hI'.stab_lt
    obtain ⟨π, hmx, hmz⟩ := relabel_maps f hx' hz' pi hrel hx hz hxl hzl
    exact Sector.Excluded.of_exchange π (fun v => permute_mem_kerOf_iff hmz v)
      (fun v => permute_mem_rowSpace_iff hmx v) h'

/-- **The distance bound through a relabelling.**  For an even cutoff `W`, every logical
operator of the sector of the original file has weight at least `W + 2`. -/
theorem check24_relabel_distance (f : CodeFile) (hx' hz' : List (List ℕ)) (pi : List ℕ)
    (W D : ℕ) (sec : Sec) (hW : Even W) (hin : checkInput f sec = true)
    (hin' : checkInput ⟨f.n, hx', hz'⟩ sec = true)
    (hrel : relabelOK f hx' hz' pi = true)
    (hjobs : ∀ j, j < numJobs ⟨f.n, hx', hz'⟩ W D sec → JobPartsW ⟨f.n, hx', hz'⟩ W D sec j) :
    ∀ v, (Sector.ofChecks (rowsC f sec) (rowsS f sec) (comm_of_checkInput f sec hin)).IsLogical v →
      W + 2 ≤ wt v := by
  intro v hv
  have h1 := check24_relabel f hx' hz' pi W D sec hin hin' hrel hjobs v hv
  have h2 := check06_even f sec hin v hv.1
  rcases hW with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  omega

end QEDVerify.Check24

/-! ### Axiom audit (only `propext`, `Classical.choice`, `Quot.sound` may appear) -/

#print axioms QEDVerify.Check24.relabel_maps
#print axioms QEDVerify.Check24.check24_relabel
#print axioms QEDVerify.Check24.check24_relabel_distance
