/-
Soundness of `check06v2`, part 2: the root enumeration of generation 1, filtered by `isCanon2`,
still reaches every chordless polygon up to a symmetry of the group `autG`.

The enumeration itself is unchanged, so `Check06.P_of_rooted` applies as it stands: the property
`P` holds for the path of every rooted polygon (a polygon numbered from a qubit of residue 0 in
its least fibre).  What is new is the descent: a rooted polygon whose name is not canonical for
`isCanon2` is mapped by a member of `autG` (a power of the fibre shift, or a torus translation)
onto a rooted polygon with a smaller key (`exists_canon2`).
-/
import QEDVerify.Check06v2Torus
import QEDVerify.Check06Enum

namespace QEDVerify.Check06v2

open Finset QEDVerify QEDVerify.Code06 QEDVerify.Check06

/-! ### Unfolding `isCanon2` -/

/-- A candidate that fails the test is a name the enumeration produces, with a smaller key. -/
theorem candOK_false {cx : Ctx} {a b key : ℕ} {N : List ℕ} {k i di : ℕ}
    (h : candOK cx a b key N k i di = false) :
    ∃ dj, rootedB cx.m (nameTr a b N k i di dj) = true ∧
      nameKey cx (nameTr a b N k i di dj) < key := by
  refine ⟨(b - N.getD i 0 % (a * b) % b) % b, ?_⟩
  have h' : (!rootedB cx.m (nameTr a b N k i di ((b - N.getD i 0 % (a * b) % b) % b)) ||
      decide (key ≤ nameKey cx (nameTr a b N k i di ((b - N.getD i 0 % (a * b) % b) % b)))) =
      false := h
  rw [Bool.or_eq_false_iff] at h'
  obtain ⟨h1, h2⟩ := h'
  constructor
  · cases hr : rootedB cx.m (nameTr a b N k i di ((b - N.getD i 0 % (a * b) % b) % b)) with
    | true => rfl
    | false =>
      rw [hr] at h1
      cases h1
  · have h3 := of_decide_eq_false h2
    omega

/-- `isCanon2` holds when generation 1 accepts the name and every candidate passes. -/
theorem isCanon2_of_forall (cx : Ctx) (a b : ℕ) (L : List ℕ)
    (h0 : isCanon cx L = true)
    (h : ∀ i, i < L.length → ∀ di, di < a →
      candOK cx a b (nameKey cx L) L L.length i di = true ∧
      candOK cx a b (nameKey cx L) (revName L L.length) L.length i di = true) :
    isCanon2 cx a b L = true := by
  unfold isCanon2
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨h0, h⟩

/-- If `L` is not canonical for `isCanon2`, either generation 1 rejects it, or a translated
rotation of `L` or of its reverse is a name the enumeration produces and has a smaller key. -/
theorem exists_of_not_isCanon2 (cx : Ctx) (a b : ℕ) (L : List ℕ)
    (h : ¬ isCanon2 cx a b L = true) :
    ¬ isCanon cx L = true ∨
    ∃ i di dj, i < L.length ∧
      ((rootedB cx.m (nameTr a b L L.length i di dj) = true ∧
          nameKey cx (nameTr a b L L.length i di dj) < nameKey cx L) ∨
       (rootedB cx.m (nameTr a b (revName L L.length) L.length i di dj) = true ∧
          nameKey cx (nameTr a b (revName L L.length) L.length i di dj) < nameKey cx L)) := by
  by_contra hno
  apply h
  apply isCanon2_of_forall
  · by_contra h0
    exact hno (Or.inl h0)
  · intro i hi di _
    constructor
    · by_contra hc
      obtain ⟨dj, h1, h2⟩ := candOK_false (Bool.eq_false_iff.2 hc)
      exact hno (Or.inr ⟨i, di, dj, hi, Or.inl ⟨h1, h2⟩⟩)
    · by_contra hc
      obtain ⟨dj, h1, h2⟩ := candOK_false (Bool.eq_false_iff.2 hc)
      exact hno (Or.inr ⟨i, di, dj, hi, Or.inr ⟨h1, h2⟩⟩)

theorem nameTr_nameOf {n : ℕ} (q : ℕ → Fin n) {k : ℕ} (hk : 0 < k) (a b i di dj : ℕ) :
    nameTr a b (nameOf q k) k i di dj =
      (List.range k).map (fun j => trQ a b di dj (q ((i + j) % k)).val) := by
  unfold nameTr
  apply List.map_congr_left
  intro j _
  simp only [getD_nameOf q (Nat.mod_lt (i + j) hk)]

/-! ### The descent -/

section Canon

variable {f : CodeFile} {sec : Sec} {a b k gmax : ℕ} {q : ℕ → Fin f.n}

/-- A rooted polygon read from the qubit `q i` and translated by `(di, dj)`, when the result is
again a name the enumeration produces, is a rooted polygon; its name is `nameTr`. -/
theorem exists_tr (hin : InputOK f sec) (ht : TorusOK f sec a b) (hq : Rooted f sec gmax k q)
    {i : ℕ} (hi : i < k) (di dj : ℕ)
    (hroot : rootedB (mkCtx f sec).m (nameTr a b (nameOf q k) k i di dj) = true) :
    ∃ σ ∈ autG f sec, ∃ q' : ℕ → Fin f.n, Rooted f sec gmax k q' ∧
      nameOf q' k = nameTr a b (nameOf q k) k i di dj ∧
      (Finset.range k).image q' = ((Finset.range k).image q).map σ.toEmbedding := by
  obtain ⟨cc, hpoly⟩ := hq.poly
  have h3 := hpoly.three
  have hk0 : 0 < k := by omega
  obtain ⟨σ, hσ, hσv⟩ := exists_autG_trQ hin ht di dj
  obtain ⟨cc', hpoly'⟩ := isPolygon_rot_map (autG_permutesRows hin σ hσ) hpoly i
  obtain ⟨q', hq'def⟩ : ∃ q' : ℕ → Fin f.n, q' = fun j => σ (q ((i + j) % k)) := ⟨_, rfl⟩
  have hname : nameOf q' k = nameTr a b (nameOf q k) k i di dj := by
    rw [nameTr_nameOf q hk0, hq'def]
    unfold nameOf
    apply List.map_congr_left
    intro j _
    exact hσv _
  rw [← hname] at hroot
  unfold rootedB at hroot
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, getD_nameOf q' hk0] at hroot
  obtain ⟨hres, hall⟩ := hroot
  refine ⟨σ, hσ, q', ⟨⟨cc', ?_⟩, hq.le, hres, ?_⟩, hname, ?_⟩
  · rw [hq'def]
    exact hpoly'
  · intro j hj
    have hmem : (q' j).val ∈ nameOf q' k := by
      unfold nameOf
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
    exact of_decide_eq_true (hall _ hmem)
  · rw [hq'def]
    ext z
    rw [Finset.mem_map]
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨q ((i + j) % k), ⟨(i + j) % k, Nat.mod_lt _ hk0, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨(j + k - i) % k, Nat.mod_lt _ hk0, ?_⟩
      have e : (i + (j + k - i) % k) % k = j := by
        rw [Nat.add_mod_mod, show i + (j + k - i) = j + k from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      rw [e]
      rfl

/-- **Descent.**  Every rooted polygon is mapped by a member of the group onto the qubit set of
a rooted polygon whose name is canonical for `isCanon2`. -/
theorem exists_canon2 (hin : InputOK f sec) (ht : TorusOK f sec a b) (gmax k : ℕ) :
    ∀ (N : ℕ) (q : ℕ → Fin f.n), Rooted f sec gmax k q →
      nameKey (mkCtx f sec) (nameOf q k) = N →
      ∃ σ ∈ autG f sec, ∃ q' : ℕ → Fin f.n, Rooted f sec gmax k q' ∧
        isCanon2 (mkCtx f sec) a b (nameOf q' k) = true ∧
        (Finset.range k).image q' = ((Finset.range k).image q).map σ.toEmbedding := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hq hN
    by_cases hcan : isCanon2 (mkCtx f sec) a b (nameOf q k) = true
    · refine ⟨Equiv.refl _, refl_mem_autG f sec, q, hq, hcan, ?_⟩
      ext z
      rw [Finset.mem_map_equiv]
      rfl
    · -- the smaller rooted polygon `q1`, reached by `σ1`
      have hstep : ∃ σ1 ∈ autG f sec, ∃ q1 : ℕ → Fin f.n, Rooted f sec gmax k q1 ∧
          nameKey (mkCtx f sec) (nameOf q1 k) < N ∧
          (Finset.range k).image q1 = ((Finset.range k).image q).map σ1.toEmbedding := by
        rcases exists_of_not_isCanon2 _ _ _ _ hcan with h1 | ⟨i, di, dj, hi, hcase⟩
        · -- generation 1: a rotation or reflection inside the root's fibre
          obtain ⟨i, hi, hcase⟩ := exists_of_not_isCanon _ _ h1
          rw [length_nameOf] at hi hcase
          have hk0 : 0 < k := by omega
          rcases hcase with ⟨hfi, hlt⟩ | ⟨hfi, hlt⟩
          · rw [getD_nameOf q hi, getD_nameOf q hk0] at hfi
            obtain ⟨σ1, hσ1, q1, hq1, hname, himg1⟩ := exists_rot hin hq hi hfi
            rw [← hname, hN] at hlt
            exact ⟨σ1, shiftG_subset_autG hin hσ1, q1, hq1, hlt, himg1⟩
          · obtain ⟨qR, hqR, hnameR, himgR, hR0⟩ := exists_rev hq
            rw [← hnameR] at hfi hlt
            rw [getD_nameOf qR hi, getD_nameOf q hk0, ← hR0] at hfi
            obtain ⟨σ1, hσ1, q1, hq1, hname, himg1⟩ := exists_rot hin hqR hi hfi
            rw [← hname, hN] at hlt
            exact ⟨σ1, shiftG_subset_autG hin hσ1, q1, hq1, hlt, by rw [himg1, himgR]⟩
        · -- generation 2: a torus translation
          rw [length_nameOf] at hi hcase
          rcases hcase with ⟨hroot, hlt⟩ | ⟨hroot, hlt⟩
          · obtain ⟨σ1, hσ1, q1, hq1, hname, himg1⟩ := exists_tr hin ht hq hi di dj hroot
            rw [← hname, hN] at hlt
            exact ⟨σ1, hσ1, q1, hq1, hlt, himg1⟩
          · obtain ⟨qR, hqR, hnameR, himgR, -⟩ := exists_rev hq
            rw [← hnameR] at hroot hlt
            obtain ⟨σ1, hσ1, q1, hq1, hname, himg1⟩ := exists_tr hin ht hqR hi di dj hroot
            rw [← hname, hN] at hlt
            exact ⟨σ1, hσ1, q1, hq1, hlt, by rw [himg1, himgR]⟩
      obtain ⟨σ1, hσ1, q1, hq1, hlt, himg1⟩ := hstep
      obtain ⟨σ2, hσ2, q2, hq2, hcan2, himg2⟩ := ih _ hlt q1 hq1 rfl
      refine ⟨σ1.trans σ2, autG_trans hσ1 hσ2, q2, hq2, hcan2, ?_⟩
      rw [himg2, himg1]
      ext z
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]

end Canon

/-- **Completeness of the root enumeration, generation 2.**  If every job of the frontier is done
for the property `P` (`JobDone`), then for every chordless polygon of the full Tanner graph with
at most `gmax` qubits some member `σ` of the group maps its qubit set to the set of a closed path
`p` whose name `p.reverse` is canonical for `isCanon2` and which has the property `P`. -/
theorem roots_complete2 (f : CodeFile) (sec : Sec) (hin : InputOK f sec) {a b : ℕ}
    (ht : TorusOK f sec a b) (gmax D : ℕ) (P : List ℕ → Prop)
    (hjobs : ∀ job ∈ frontier (mkCtx f sec) gmax D, JobDone (mkCtx f sec) gmax P job) :
    ∀ (x : Fin f.n ⊕ Fin (checks f sec).length)
      (c : (tanner (rowsC f sec) Finset.univ).Walk x x),
      c.IsCycle → Chordless (rowsC f sec) c → c.length ≤ 2 * gmax →
      ∃ σ ∈ autG f sec, ∃ p : List ℕ, isCanon2 (mkCtx f sec) a b p.reverse = true ∧ P p ∧
        p.Nodup ∧ (∀ y ∈ p, y < f.n) ∧ (qubitsOf c).map σ.toEmbedding = rowSet f.n p := by
  classical
  intro x c hc hch hlen
  have hm := hin.m_pos
  have h3 := hc.three_le_length
  have hcard := two_mul_card_qubitsOf hc
  have hne : (qubitsOf c).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a0, ha, hamin⟩ := Finset.exists_min_image (qubitsOf c)
    (fun y : Fin f.n => y.val / (mkCtx f sec).m) hne
  obtain ⟨j, hj1, hj2⟩ := exists_shift_iterate_anchor hm a0.val
  obtain ⟨σ1, hσ1, hσ1v⟩ := exists_shiftG hin j
  obtain ⟨y, c1, hc1, hlen1, hqu1, hch1⟩ :=
    exists_cycle_of_permutesRows (shiftG_permutesRows hin σ1 hσ1)
      (L := univ) (L' := univ) (fun _ _ => Finset.mem_univ _) hc
  have hch1' := hch1 hch
  have hr : Sum.inl (σ1 a0) ∈ c1.support := by
    rw [← mem_qubitsOf, hqu1]
    exact Finset.mem_map.2 ⟨a0, ha, rfl⟩
  obtain ⟨c2, hc2def⟩ : ∃ c2 : (tanner (rowsC f sec) univ).Walk (Sum.inl (σ1 a0)) (Sum.inl (σ1 a0)),
      c2 = c1.rotate (Sum.inl (σ1 a0)) hr := ⟨_, rfl⟩
  have hc2 : c2.IsCycle := by
    rw [hc2def]
    exact hc1.rotate hr
  have hsup : ∀ z, z ∈ c2.support ↔ z ∈ c1.support := by
    intro z
    rw [hc2def]
    exact c1.mem_support_rotate_iff (Sum.inl (σ1 a0)) hr
  have hedg : ∀ e, e ∈ c2.edges ↔ e ∈ c1.edges := by
    intro e
    rw [hc2def]
    exact (c1.rotate_edges (Sum.inl (σ1 a0)) hr).mem_iff
  have hch2 : Chordless (rowsC f sec) c2 := by
    intro e q q' hneq hq hq' hqe hq'e
    rw [hsup] at hq hq'
    rw [hedg, hedg]
    exact hch1' e q q' hneq hq hq' hqe hq'e
  have hlen2 : c2.length = c1.length := by
    rw [hc2def]
    exact c1.length_rotate _ _
  have hqu2 : qubitsOf c2 = qubitsOf c1 := by
    ext z
    rw [mem_qubitsOf, mem_qubitsOf, hsup]
  obtain ⟨k, q, cc, hpoly, hq0, hk2, himg⟩ :=
    exists_isPolygon_of_chordless_cycle hin.squareFree hc2 hch2
  have hk : k ≤ gmax := by omega
  have hrooted : Rooted f sec gmax k q := by
    refine ⟨⟨cc, hpoly⟩, hk, ?_, ?_⟩
    · rw [hq0, hσ1v, hj1, Nat.mul_mod_left]
    · intro i hi
      have h1 : q i ∈ (Finset.range k).image q :=
        Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
      rw [himg, hqu2, hqu1] at h1
      obtain ⟨b0, hb, hbq⟩ := Finset.mem_map.1 h1
      rw [hq0, ← hbq]
      show (σ1 a0).val / (mkCtx f sec).m ≤ (σ1 b0).val / (mkCtx f sec).m
      rw [hσ1v, hσ1v, hj2, hj2]
      exact hamin b0 hb
  obtain ⟨σ2, hσ2, q', hq', hcan, himg'⟩ := exists_canon2 hin ht gmax k _ q hrooted rfl
  obtain ⟨cc', hpoly'⟩ := hq'.poly
  have hP := P_of_rooted hin D P hjobs hpoly' hq'.le hq'.res hq'.fib
  refine ⟨σ1.trans σ2, autG_trans (shiftG_subset_autG hin hσ1) hσ2, pth q' k, ?_, hP, ?_, ?_, ?_⟩
  · rw [pth_reverse]
    exact hcan
  · rw [← List.nodup_reverse, pth_reverse]
    unfold nameOf
    apply List.Nodup.map_on _ List.nodup_range
    intro s hs t ht' hst
    exact hpoly'.inj s (List.mem_range.1 hs) t (List.mem_range.1 ht') (Fin.ext hst)
  · intro y hy
    obtain ⟨t, _, rfl⟩ := mem_pth.1 hy
    exact (q' t).isLt
  · have h4 : (qubitsOf c).map (σ1.trans σ2).toEmbedding
        = ((Finset.range k).image q).map σ2.toEmbedding := by
      rw [himg, hqu2, hqu1]
      ext z
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply]
    rw [h4, ← himg']
    ext z
    rw [mem_rowSet, mem_pth, Finset.mem_image]
    constructor
    · rintro ⟨t, ht', rfl⟩
      exact ⟨t, Finset.mem_range.1 ht', rfl⟩
    · rintro ⟨t, ht', h⟩
      exact ⟨t, Finset.mem_range.2 ht', (Fin.ext h).symm⟩

end QEDVerify.Check06v2

#print axioms QEDVerify.Check06v2.exists_canon2
#print axioms QEDVerify.Check06v2.roots_complete2
