/-
Verified checker for code11–code13: the sector exchange (C11-R3, C12-R3, C13-R3).

`check11_exchange`: if `checkInput11 f` and `checkExch11 f` hold and every job of sector Z at
cutoff `W` returns `true`, sector X has no nontrivial logical operator of weight `≤ W` either.
`checkExch11` tests that the transposition of both arrays is an involution of the qubits mapping
the rows of `hx` to rows of `hz` and back; the transfer is `excluded_exchange` of `Code08.lean`.
-/
import QEDVerify.Check11Sound

namespace QEDVerify.Check11

open QEDVerify QEDVerify.Check08 QEDVerify.Check08v2

/-- An involution of `0 … n-1` as a permutation of `Fin n`. -/
def tauT {n : ℕ} (tr : ℕ → ℕ) (h : ∀ g, g < n → tr g < n ∧ tr (tr g) = g) : Equiv.Perm (Fin n) where
  toFun g := ⟨tr g.val, (h g.val g.isLt).1⟩
  invFun g := ⟨tr g.val, (h g.val g.isLt).1⟩
  left_inv g := Fin.ext (h g.val g.isLt).2
  right_inv g := Fin.ext (h g.val g.isLt).2

theorem mapsRows_into {n : ℕ} {tr : ℕ → ℕ} (h : ∀ g, g < n → tr g < n ∧ tr (tr g) = g)
    {R R' : List (List ℕ)} (hR : ∀ r ∈ R, ∀ g ∈ r, g < n) (hm : mapsRows tr R R' = true) :
    ∀ i : Fin R.length, ∃ j : Fin R'.length,
      rowSet n (R'.get j) = (rowSet n (R.get i)).map (tauT tr h).toEmbedding := by
  intro i
  obtain ⟨r', hr', hsame⟩ := List.any_eq_true.1 (List.all_eq_true.1 hm (R.get i) (List.get_mem R i))
  obtain ⟨j, hj⟩ := List.get_of_mem hr'
  refine ⟨j, ?_⟩
  rw [hj]
  ext q
  rw [mem_rowSet, Finset.mem_map, ← Wlog.sameSet_iff hsame q.val, List.mem_map]
  constructor
  · rintro ⟨g, hg, hgq⟩
    have hgn : g < n := hR _ (List.get_mem R i) g hg
    refine ⟨⟨g, hgn⟩, mem_rowSet.2 hg, ?_⟩
    apply Fin.ext
    exact hgq
  · rintro ⟨p, hp, hpq⟩
    refine ⟨p.val, mem_rowSet.1 hp, ?_⟩
    rw [← hpq]
    rfl

theorem rowsOnto_tr {n : ℕ} {tr : ℕ → ℕ} (h : ∀ g, g < n → tr g < n ∧ tr (tr g) = g)
    {R R' : List (List ℕ)} (hR : ∀ r ∈ R, ∀ g ∈ r, g < n) (hR' : ∀ r ∈ R', ∀ g ∈ r, g < n)
    (h1 : mapsRows tr R R' = true) (h2 : mapsRows tr R' R = true) :
    Code08.RowsOnto (tauT tr h) (fun i : Fin R.length => rowSet n (R.get i))
      (fun j : Fin R'.length => rowSet n (R'.get j)) := by
  refine ⟨mapsRows_into h hR h1, fun j => ?_⟩
  obtain ⟨i, hi⟩ := mapsRows_into h hR' h2 j
  refine ⟨i, ?_⟩
  show (rowSet n (R.get i)).map (tauT tr h).toEmbedding = rowSet n (R'.get j)
  rw [hi, Finset.map_map]
  ext q
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, hpq⟩
    have : p = q := by
      rw [← hpq]
      exact Fin.ext (h p.val p.isLt).2.symm
    rw [← this]
    exact hp
  · intro hq
    exact ⟨q, hq, Fin.ext (h q.val q.isLt).2⟩

theorem checkExch11_parts {f : CodeFile} (h : checkExch11 f = true) :
    ∃ tr : ℕ → ℕ, (∀ g, g < f.n → tr g < f.n ∧ tr (tr g) = g) ∧
      mapsRows tr f.hx f.hz = true ∧ mapsRows tr f.hz f.hx = true := by
  unfold checkExch11 at h
  simp only at h
  obtain ⟨h1, h3⟩ := Bridge.and_true' h
  obtain ⟨h0, h2⟩ := Bridge.and_true' h1
  refine ⟨_, fun g hg => ?_, h2, h3⟩
  obtain ⟨h4, h5⟩ := Bridge.and_true' (Bridge.allR_iff.1 h0 g hg)
  exact ⟨of_decide_eq_true h4, beq_iff_eq.1 h5⟩

/-- **Sector exchange.**  With the exchange test, the jobs of sector Z exclude light logicals
of sector X as well. -/
theorem check11_exchange (f : CodeFile) (W : ℕ) (hin : checkInput11 f = true)
    (hex : checkExch11 f = true)
    (hjobs : ∀ j, j < numJobs11 f W .Z → checkJob11 f W .Z j = true) :
    ∀ v, (Sector.ofChecks (checks f .X) (stabs f .X) (check11_comm hin .X)).IsLogical v →
      W < wt v := by
  obtain ⟨tr, htr, h1, h2⟩ := checkExch11_parts hex
  have hcomm := (checkInput11_parts hin).2.2
  have hrows : (∀ r ∈ f.hx, ∀ g ∈ r, g < f.n) ∧ (∀ r ∈ f.hz, ∀ g ∈ r, g < f.n) := by
    unfold commOK at hcomm
    obtain ⟨h12, -⟩ := Bridge.and_true' hcomm
    obtain ⟨ha, hb⟩ := Bridge.and_true' h12
    exact ⟨fun r hr g hg => (Bridge.rows_ok ha r hr).2 g hg,
      fun r hr g hg => (Bridge.rows_ok hb r hr).2 g hg⟩
  have hZ := check11_excluded f W .Z hin hjobs
  exact Code08.excluded_exchange (checks f .Z) (stabs f .Z) (check11_comm hin .Z)
    (check11_comm hin .X) (tauT tr htr)
    (rowsOnto_tr htr hrows.1 hrows.2 h1 h2) (rowsOnto_tr htr hrows.2 hrows.1 h2 h1) hZ

end QEDVerify.Check11

#print axioms QEDVerify.Check11.check11_exchange
