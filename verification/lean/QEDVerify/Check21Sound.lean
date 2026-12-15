/-
Soundness of the verified checker `check21` (affine-flat cover, code21).

## What is proved

`check21_sound`: let `f` be a parsed input file, `W ≤ 28` a cutoff and `sec` a sector.  If

* `checkInput f sec = true` (commutation, syndrome columns, the primary rows partition the qubits,
  the shift is a symmetry of both row families and rotates the primary rows, the labels are
  distinct, and the stored planes meet every pair of nonzero functionals), and
* `checkJob f W sec j = true` for every job `j < numJobs f W sec`,

then the sector `sec` of the CSS code of `f` has no nontrivial logical operator of weight `≤ W`:

  `∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) _).IsLogical v → W < wt v`.

`checks`, `stabs`, `Sector.ofChecks`, `IsLogical`, `wt` are those of `Check29Geom` / `Basic.lean`
(the same as for `check29`).  No property of the code is a hypothesis; `W ≤ 28` is needed because
the evaluation-code lemma is used for at most 14 events (so that three outside events lie in rows of
three different values).

## The argument (rule numbers of the code21 section of `verification/rules/BY_CODE.md`)

Let `v` be a logical operator of weight `≤ W`.
* C21-R6, R7 — `flat_shape` (from `Code21.evaluation_code_lemma`): affine `f₁`, `f₂` with
  independent gradients such that the events of `v` outside `{f₁ = f₂ = 0}` number `J ≤ 1`, or
  `J = 2` in rows of one value, or `J = 3` in three rows of three values.
* C21-R8 — `planes_find`, `plane_colour` (`Check21Chars`): a stored plane and a rotation `j` with
  `{f₁ = f₂ = 0}` rotated = the rows of one colour `d`; `shift_isAut`, `rot_pow` (`Check21Shift`):
  `v' = v ∘ σʲ` is a logical operator of the same weight whose row multiplicities are those of `v`
  rotated.
* C21-R9 — `cov_sound` (`Check21Cover`): a block of the job (plane, `d`, part) contains every
  occupied main row of `v'` (at most `W/2 − J` of them).
* `exists_pairs` (`Check21Pairs`): the outside part of `v'` is `J` disjoint pairs inside rows.
* C21-R10 … R15 — `block_sound` (`Check21BlockSound`, on `block_core` and the join lemmas): the
  block's elimination, full reduction, signatures, buckets and coset search would have reported
  `v'`; since the job passed, contradiction.

## What is trusted

The Lean kernel, the definitions of `Basic.lean`, the three standard axioms, and — for the passage
from this theorem to a statement about a file — the Lean compiler and runtime that evaluate
`checkInput` and `checkJob` natively, including Lean's JSON parser.
-/
import QEDVerify.Check21Pairs

namespace QEDVerify.Check21

open QEDVerify QEDVerify.Check29 Finset

/-! ### Small facts -/

theorem jobStats_eq (c : Ctx) {pl d part : ℕ} (hd : d < 4) (hp : part < 3) :
    jobStats c (3 * (4 * pl + d) + part) =
      sumList (c.block part d (fun q => colorOf (c.planeChars pl).1 (c.planeChars pl).2
        (c.prep.rowOf.getD q 0) != d) (c.events pl d).1 (c.events pl d).2) (c.blocks pl d part) {} := by
  unfold jobStats
  have h1 : (3 * (4 * pl + d) + part) / 3 = 4 * pl + d := by omega
  have h2 : (3 * (4 * pl + d) + part) % 3 = part := by omega
  have h3 : (4 * pl + d) / 4 = pl := by omega
  have h4 : (4 * pl + d) % 4 = d := by omega
  simp only [h1, h2, h3, h4]

theorem chrOf_zero (lam : Array ℕ) : chrOf lam 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_chrOf, Nat.zero_testBit]
  have : par11 (0 &&& lam.getD t 0) = false := by
    rw [Nat.zero_and]; rfl
  rw [this, Bool.and_false]

theorem bz_add_eq_zero (b : Bool) (c : ZMod 2) : bz b + c = 0 ↔ b = decide (c = 1) := by
  rcases zmod2_cases c with rfl | rfl <;> cases b <;> decide

theorem evQ_disj : ∀ {E : List (ℕ × ℕ)}, (evQ E).Nodup → ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
  | [], _, e, he, _, _, _ => absurd he List.not_mem_nil
  | x :: E, hnd, e, he, e', he', hne => by
    have hnd' : (x.1 :: x.2 :: evQ E).Nodup := hnd
    obtain ⟨h1, hnd2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨h2, hnd3⟩ := List.nodup_cons.1 hnd2
    have hmemQ : ∀ y ∈ E, y.1 ∈ evQ E ∧ y.2 ∈ evQ E := by
      intro y hy
      clear hnd hnd' hnd2 hnd3 h1 h2 he he' hne
      induction E with
      | nil => exact absurd hy List.not_mem_nil
      | cons z E ih =>
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨a, b⟩ := ih hy
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩
    rcases List.mem_cons.1 he with h3 | h3 <;> rcases List.mem_cons.1 he' with h4 | h4
    · exact absurd (h3.trans h4.symm) hne
    · subst h3
      obtain ⟨a, b⟩ := hmemQ e' h4
      refine ⟨fun h => h1 (List.mem_cons_of_mem _ (h ▸ a)), fun h => h1 (List.mem_cons_of_mem _ (h ▸ b)),
        fun h => h2 (h ▸ a), fun h => h2 (h ▸ b)⟩
    · subst h4
      obtain ⟨a, b⟩ := hmemQ e h3
      refine ⟨fun h => h1 (List.mem_cons_of_mem _ (h.symm ▸ a)), fun h => h2 (h.symm ▸ a),
        fun h => h1 (List.mem_cons_of_mem _ (h.symm ▸ b)), fun h => h2 (h.symm ▸ b)⟩
    · exact evQ_disj hnd3 e h3 e' h4 hne

theorem evQ_nodup_list : ∀ {E : List (ℕ × ℕ)}, (evQ E).Nodup → E.Nodup
  | [], _ => List.nodup_nil
  | x :: E, hnd => by
    have hnd' : (x.1 :: x.2 :: evQ E).Nodup := hnd
    obtain ⟨h1, hnd2⟩ := List.nodup_cons.1 hnd'
    obtain ⟨-, hnd3⟩ := List.nodup_cons.1 hnd2
    refine List.nodup_cons.2 ⟨fun hx => ?_, evQ_nodup_list hnd3⟩
    apply h1
    apply List.mem_cons_of_mem
    clear hnd hnd' hnd2 hnd3 h1
    induction E with
    | nil => exact absurd hx List.not_mem_nil
    | cons z E ih =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))

/-- The checks and the stabilizers of the sector commute, for a file that passes `checkInput`. -/
theorem check21_comm {f : CodeFile} {sec : Sec} (h : checkInput f sec = true) :
    ∀ i k, parityOn (checks f sec i) (indicator (stabs f sec k)) = 0 :=
  comm_of_commOK (checkInput_parts h).1 sec

/-! ### The geometry: from the flat to a job and a block -/

set_option maxRecDepth 100000 in
theorem mkPrep_chars (f : CodeFile) (sec : Sec) :
    (mkPrep f sec).chars = mkChars (mkPrep f sec).lam := rfl

theorem sum_mul_two_eq {ι : Type*} (s : Finset ι) (m c : ι → ℕ) (h : ∀ t ∈ s, 2 * m t = c t) :
    2 * ∑ t ∈ s, m t = ∑ t ∈ s, c t := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl h

/-- **Geometry core.**  `α`, `β` (ordered by their numbers) and the shape of the flat for `v`. -/
theorem geom_core {f : CodeFile} {sec : Sec} (hin : checkInput f sec = true) {W : ℕ} (hW : W ≤ 28)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true)
    {v : Fin f.n → ZMod 2}
    (hlog : (Sector.ofChecks (checks f sec) (stabs f sec) (check21_comm hin)).IsLogical v)
    (hwt : wt v ≤ W)
    {α β : Fin 11 → ZMod 2} {cα cβ : ZMod 2} (hα : α ≠ 0) (hlt : vecNat α 11 < vecNat β 11)
    {coset : Fin (mkPrep f sec).P → ZMod 2 × ZMod 2}
    (hcoset : ∀ t, coset t =
      (Code21.aff α cα (fun i => bz (((mkPrep f sec).lam.getD t.val 0).testBit i.val)),
       Code21.aff β cβ (fun i => bz (((mkPrep f sec).lam.getD t.val 0).testBit i.val))))
    {m : Fin (mkPrep f sec).P → ℕ}
    (hm : ∀ t, m t = (supp v ∩ rowSet f.n (rowAt (hRows f sec) t.val)).card / 2)
    {out : Finset (Fin (mkPrep f sec).P)} (hout : out = univ.filter fun t => coset t ≠ 0 ∧ 0 < m t)
    (hshape : (∑ t ∈ out, m t ≤ 1) ∨ (∑ t ∈ out, m t = 2 ∧ ∀ t ∈ out, ∀ t' ∈ out, coset t = coset t') ∨
      (∑ t ∈ out, m t = 3 ∧ out.card = 3 ∧ ∀ t ∈ out, ∀ t' ∈ out, coset t = coset t' → t = t')) :
    False := by
  classical
  obtain ⟨hc, hscol, hprim, hshift, hlamOK, hplanes⟩ := checkInput_parts hin
  obtain ⟨hP0, hPR, hrowOf, hrowQ⟩ := prim_facts hprim
  set primN : ℕ → Finset (Fin f.n) := fun t => rowSet f.n (rowAt (hRows f sec) t) with hprimN
  set rowOf : ℕ → ℕ := fun q => (mkPrep f sec).rowOf.getD q 0 with hrowOfdef
  have hlamsz : (mkPrep f sec).lam.size = (mkPrep f sec).P := by
    unfold lamOK at hlamOK; simp only [Bool.and_eq_true, beq_iff_eq] at hlamOK; exact hlamOK.1
  have hker : v ∈ kerOf (fun i : Fin (hRows f sec).length => rowSet f.n ((hRows f sec).get i)) := hlog.1
  -- the plane and the rotation
  have ha1 : vecNat α 11 < 2048 := vecNat_lt α
  have ha2 : vecNat β 11 < 2048 := vecNat_lt β
  obtain ⟨pl, jj, hok⟩ := planes_find hplanes ha1 ha2 (vecNat_ne_zero hα) hlt
  obtain ⟨hjj, hx, hy, hxy⟩ := okPair_parts hok
  set w1 := (mkPrep f sec).chars.getD ((mkPrep f sec).planes.getD pl (0, 0)).1 0 with hw1
  set w2 := (mkPrep f sec).chars.getD ((mkPrep f sec).planes.getD pl (0, 0)).2 0 with hw2
  set x := rotR (mkPrep f sec).P jj ((mkPrep f sec).chars.getD (vecNat α 11) 0) with hxdef
  set y := rotR (mkPrep f sec).P jj ((mkPrep f sec).chars.getD (vecNat β 11) 0) with hydef
  have hchars : ∀ a, a < 2048 → (mkPrep f sec).chars.getD a 0 = chrOf (mkPrep f sec).lam a := by
    intro a ha
    rw [mkPrep_chars]
    unfold mkChars
    rw [getD_ofFn, dif_pos ha]
  have hpl : pl < (mkPrep f sec).planes.size := by
    by_contra hge
    have h0 : (mkPrep f sec).planes.getD pl (0, 0) = (0, 0) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have hw10 : w1 = 0 := by rw [hw1, h0]; simp only []; rw [hchars 0 (by decide), chrOf_zero]
    have hw20 : w2 = 0 := by rw [hw2, h0]; simp only []; rw [hchars 0 (by decide), chrOf_zero]
    have hx0 : x = 0 := by rcases hx with h | h | h <;> simp [h, hw10, hw20]
    have hy0 : y = 0 := by rcases hy with h | h | h <;> simp [h, hw10, hw20]
    exact hxy (hx0.trans hy0.symm)
  -- the bits of the rotated characters are the values of the affine functions
  have hcharlt : ∀ a, a < 2048 → (mkPrep f sec).chars.getD a 0 < 2 ^ (mkPrep f sec).P := by
    intro a ha; rw [hchars a ha, ← hlamsz]; exact chrOf_lt _ _
  have hX : ∀ t, t < (mkPrep f sec).P → x.testBit t = par11 (vecNat α 11 &&& (mkPrep f sec).lam.getD ((t + jj) % (mkPrep f sec).P) 0) := by
    intro t ht
    rw [hxdef, testBit_rotR hjj (hcharlt _ ha1) ht, hchars _ ha1, testBit_chrOf, hlamsz,
      decide_eq_true (Nat.mod_lt _ hP0), Bool.true_and]
  have hY : ∀ t, t < (mkPrep f sec).P → y.testBit t = par11 (vecNat β 11 &&& (mkPrep f sec).lam.getD ((t + jj) % (mkPrep f sec).P) 0) := by
    intro t ht
    rw [hydef, testBit_rotR hjj (hcharlt _ ha2) ht, hchars _ ha2, testBit_chrOf, hlamsz,
      decide_eq_true (Nat.mod_lt _ hP0), Bool.true_and]
  set rot : ℕ → Fin (mkPrep f sec).P := fun t => ⟨(t + jj) % (mkPrep f sec).P, Nat.mod_lt _ hP0⟩ with hrot
  have hcosrot : ∀ t, t < (mkPrep f sec).P → coset (rot t) = (bz (x.testBit t) + cα, bz (y.testBit t) + cβ) := by
    intro t ht
    rw [hcoset, aff_bit, aff_bit, hX t ht, hY t ht]
  obtain ⟨⟨d, hd4, hdcol⟩, hrel⟩ := plane_colour hx hy hxy (decide (cα = 1), decide (cβ = 1))
  have hmain0 : ∀ t, t < (mkPrep f sec).P → (coset (rot t) = 0 ↔ colorOf w1 w2 t = d) := by
    intro t ht
    rw [hcosrot t ht, ← hdcol t, Prod.mk_eq_zero, Prod.mk.injEq, bz_add_eq_zero, bz_add_eq_zero]
  have hrel' : ∀ t t', t < (mkPrep f sec).P → t' < (mkPrep f sec).P →
      (coset (rot t) = coset (rot t') ↔ colorOf w1 w2 t = colorOf w1 w2 t') := by
    intro t t' ht ht'
    rw [hcosrot t ht, hcosrot t' ht', ← hrel t t', Prod.mk.injEq, Prod.mk.injEq]
    have hb : ∀ a b : Bool, ∀ c : ZMod 2, bz a + c = bz b + c ↔ a = b := by
      intro a b c; rcases zmod2_cases c with rfl | rfl <;> cases a <;> cases b <;> decide
    rw [hb, hb]
  -- the shift
  obtain ⟨σ, hσ, hrot1⟩ := shift_isAut hin (check21_comm hin)
  have hτ := isAut_symm (Code24.isAut_pow hσ jj)
  set v' := permute (σ ^ jj).symm v with hv'
  have hlog' := (hτ.isLogical_permute v).2 hlog
  have hwt' : wt v' ≤ W := by rw [hv', wt_permute]; exact hwt
  have hker' : v' ∈ kerOf (fun i : Fin (hRows f sec).length => rowSet f.n ((hRows f sec).get i)) := hlog'.1
  have hrotj := rot_pow (prim := fun t => rowSet f.n (rowAt (hRows f sec) t)) hP0 hrot1 jj
  have hcard' : ∀ t, t < (mkPrep f sec).P → (supp v' ∩ primN t).card = (supp v ∩ primN ((t + jj) % (mkPrep f sec).P)).card := by
    intro t ht
    have h1 : supp v' ∩ primN t = (supp v ∩ (primN t).map (σ ^ jj).toEmbedding).map
        (σ ^ jj).symm.toEmbedding := by
      ext q
      simp only [hv', supp_permute, Finset.mem_inter, Finset.mem_map_equiv, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    rw [h1, Finset.card_map, ← hrotj t ht]
  -- row multiplicities of `v'`
  set m' : ℕ → ℕ := fun t => (supp v' ∩ primN t).card / 2 with hm'
  have hm'rot : ∀ t, t < (mkPrep f sec).P → m' t = m (rot t) := by
    intro t ht
    show (supp v' ∩ primN t).card / 2 = m (rot t)
    rw [hm, hcard' t ht]
  have heven' : ∀ t, Even (supp v' ∩ primN t).card := by
    intro t
    have := even_card_of_parity (parity_rowAt hker' t)
    rwa [Finset.inter_comm] at this
  have hm'2 : ∀ t, 2 * m' t = (supp v' ∩ primN t).card := by
    intro t; obtain ⟨k, hk⟩ := heven' t
    show 2 * ((supp v' ∩ primN t).card / 2) = _
    omega
  -- sums over the rows
  set e := rotFin (mkPrep f sec).P jj hP0 with he
  have herot : ∀ t : Fin (mkPrep f sec).P, e t = rot t.val := fun t => rfl
  have hsumrot : ∀ g : Fin (mkPrep f sec).P → ℕ, ∑ t : Fin (mkPrep f sec).P, g (rot t.val) = ∑ s : Fin (mkPrep f sec).P, g s := by
    intro g
    have := Equiv.sum_comp e g
    simp only [herot] at this
    exact this
  -- the number of outside events of `v'`
  set J := ∑ t ∈ out, m t with hJ
  have hJ' : ∑ t : Fin (mkPrep f sec).P with colorOf w1 w2 t.val ≠ d, m' t.val = J := by
    have h1 : ∑ t : Fin (mkPrep f sec).P with colorOf w1 w2 t.val ≠ d, m' t.val =
        ∑ t : Fin (mkPrep f sec).P, (if coset (rot t.val) ≠ 0 then m (rot t.val) else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t _
      rw [hm'rot t.val t.isLt]
      by_cases h : colorOf w1 w2 t.val = d
      · rw [if_neg (not_not.2 h), if_neg (not_not.2 ((hmain0 t.val t.isLt).2 h))]
      · rw [if_pos h, if_pos (fun h' => h ((hmain0 t.val t.isLt).1 h'))]
    rw [h1, hsumrot (fun s => if coset s ≠ 0 then m s else 0), hJ, hout, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _
    by_cases h1 : coset s ≠ 0
    · by_cases h2 : 0 < m s
      · rw [if_pos h1, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg (fun h => h2 h.2)]; omega
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  -- the total number of events
  have hk : 2 * ∑ t : Fin (mkPrep f sec).P, m' t.val = wt v' := by
    rw [sum_mul_two_eq _ _ (fun t : Fin (mkPrep f sec).P => (supp v' ∩ primN t.val).card) (fun t _ => hm'2 t.val)]
    have hpart : ∀ q : Fin f.n, ∃! t : Fin (mkPrep f sec).P, q ∈ primN t.val := by
      intro q
      refine ⟨⟨rowOf q.val, (hrowQ q.val q.isLt).1⟩, mem_rowSet.2 (hrowQ q.val q.isLt).2, ?_⟩
      intro t ht
      exact Fin.ext (hrowOf t.val t.isLt q.val (mem_rowSet.1 ht)).symm
    have := Code21.sum_card_inter_prim (fun t : Fin (mkPrep f sec).P => primN t.val) hpart (supp v')
    unfold wt
    rw [← this]
  have hkW : ∑ t : Fin (mkPrep f sec).P, m' t.val ≤ W / 2 := by omega
  have hsplit : ∑ t : Fin (mkPrep f sec).P, m' t.val = (∑ t : Fin (mkPrep f sec).P with colorOf w1 w2 t.val = d, m' t.val) + J := by
    rw [← hJ', Finset.sum_filter_add_sum_filter_not]
  -- the part
  have hpart3 : J ≤ 1 ∨ J = 2 ∨ (J = 3 ∧ out.card = 3) := by
    rcases hshape with h | ⟨h, -⟩ | ⟨h, h', -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have cont : ∀ part : ℕ, part < 3 →
      (∑ t : Fin (mkPrep f sec).P with colorOf w1 w2 t.val = d, m' t.val) ≤ tOf W part →
      ¬ ((part == 1 && W / 2 < 2) || (part == 2 && W / 2 < 3)) = true →
      ((part = 0 ∧ J ≤ 1) ∨ (part = 1 ∧ J = 2) ∨ (part = 2 ∧ J = 3 ∧ out.card = 3)) → False := by
    intro part hpart_lt htOf hnotdeg hpk
    -- the occupied main rows lie in a block
    set c := mkCtx f W sec with hcdef
    have hcp : c.prep = mkPrep f sec := rfl
    have hcW : c.W = W := rfl
    have hpc : c.planeChars pl = (w1, w2) := rfl
    set S : Finset ℕ := (Finset.range (mkPrep f sec).P).filter fun t => colorOf w1 w2 t = d ∧ 0 < m' t with hS
    have hSsub : ∀ t ∈ S, t ∈ c.mainRows pl d := by
      intro t ht
      obtain ⟨ht1, ht2, -⟩ := Finset.mem_filter.1 ht
      unfold Ctx.mainRows
      rw [hpc, List.mem_filter]
      exact ⟨List.mem_range.2 (by rw [hcp]; exact Finset.mem_range.1 ht1), by simpa using ht2⟩
    have hScard : S.card ≤ tOf W part := by
      refine le_trans ?_ htOf
      have h1 : S.card = ((univ : Finset (Fin (mkPrep f sec).P)).filter
          fun t => colorOf w1 w2 t.val = d ∧ 0 < m' t.val).card := by
        rw [hS]
        apply Finset.card_bij (fun t ht => (⟨t, Finset.mem_range.1 (Finset.mem_filter.1 ht).1⟩ : Fin (mkPrep f sec).P))
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.1 ht).2
        · intro a _ b _ h; exact congrArg Fin.val h
        · intro t ht
          refine ⟨t.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 t.isLt,
            (Finset.mem_filter.1 ht).2⟩, rfl⟩
      rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_le_sum; intro t _
      by_cases h : colorOf w1 w2 t.val = d
      · by_cases h' : 0 < m' t.val
        · rw [if_pos ⟨h, h'⟩, if_pos h]; omega
        · rw [if_neg (fun hh => h' hh.2)]; exact Nat.zero_le _
      · rw [if_neg (fun hh => h hh.1), if_neg h]
    have hblocks : c.blocks pl d part = cov (fun n t b => c.tab.choice n t b)
        ((c.mainRows pl d).length + 1) (c.mainRows pl d) (tOf c.W part) (budgetOf part) := by
      unfold Ctx.blocks
      rw [hcW]
      rw [if_neg hnotdeg]
    obtain ⟨B, hBcov, hSB⟩ := cov_sound (fun n t b => c.tab.choice n t b)
      ((c.mainRows pl d).length + 1) (c.mainRows pl d) (tOf c.W part) (budgetOf part) S hSsub
      (by rw [hcW]; exact hScard)
    have hBmem : B ∈ c.blocks pl d part := by rw [hblocks]; exact hBcov
    -- the job passed, so the block passed
    have hjlt : 3 * (4 * pl + d) + part < numJobs f W sec := by
      show _ < 12 * (mkPrep f sec).planes.size
      omega
    have hjob := hjobs _ hjlt
    have hjob' : (jobStats c (3 * (4 * pl + d) + part)).bad = 0 := beq_iff_eq.1 hjob
    rw [jobStats_eq c hd4 hpart_lt] at hjob'
    have hBbad := (sumList_bad _ _ _ hjob').2 B hBmem
    -- the outside part of `v'` in pairs
    set O := (supp v').filter fun q => colorOf w1 w2 (rowOf q.val) ≠ d with hO
    have hOrow : ∀ t, t < (mkPrep f sec).P → O ∩ primN t = if colorOf w1 w2 t ≠ d then supp v' ∩ primN t else ∅ := by
      intro t ht
      ext q
      simp only [hO, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hq : rowOf q.val = t := hrowOf t ht q.val (mem_rowSet.1 h3)
        rw [hq] at h2
        rw [if_pos h2]; exact Finset.mem_inter.2 ⟨h1, h3⟩
      · intro h
        split_ifs at h with h2
        · obtain ⟨h1, h3⟩ := Finset.mem_inter.1 h
          have hq : rowOf q.val = t := hrowOf t ht q.val (mem_rowSet.1 h3)
          exact ⟨⟨h1, by rw [hq]; exact h2⟩, h3⟩
        · exact absurd h (Finset.notMem_empty q)
    have hOeven : ∀ t, t < (mkPrep f sec).P → Even (O ∩ primN t).card := by
      intro t ht
      rw [hOrow t ht]
      split_ifs
      · exact heven' t
      · simp
    obtain ⟨E, hEnd, hEmem, hEprop, hElen⟩ := exists_pairs rowOf primN
      (fun q => ⟨(hrowQ q.val q.isLt).1, mem_rowSet.2 (hrowQ q.val q.isLt).2⟩)
      (fun q t ht hq => hrowOf t ht q.val (mem_rowSet.1 hq)) O.card O le_rfl hOeven
    have hOcard : O.card = 2 * J := by
      have hpartO : ∀ q : Fin f.n, ∃! t : Fin (mkPrep f sec).P, q ∈ primN t.val := by
        intro q
        refine ⟨⟨rowOf q.val, (hrowQ q.val q.isLt).1⟩, mem_rowSet.2 (hrowQ q.val q.isLt).2, ?_⟩
        intro t ht
        exact Fin.ext (hrowOf t.val t.isLt q.val (mem_rowSet.1 ht)).symm
      rw [← Code21.sum_card_inter_prim (fun t : Fin (mkPrep f sec).P => primN t.val) hpartO O, ← hJ',
        Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t _
      rw [hOrow t.val t.isLt]
      split_ifs with h
      · exact (hm'2 t.val).symm
      · simp
    have hElen' : E.length = J := by omega
    -- every qubit of an event lies in an outside row, in the support
    have hEO : ∀ e ∈ E, (∃ q ∈ O, q.val = e.1) ∧ (∃ q ∈ O, q.val = e.2) := by
      intro e he
      have h1 : e.1 ∈ evQ E := by
        clear hEmem hEprop hElen hEnd hElen'
        induction E with
        | nil => exact absurd he List.not_mem_nil
        | cons z E ih =>
          rcases List.mem_cons.1 he with rfl | he
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih he))
      have h2 : e.2 ∈ evQ E := by
        clear hEmem hEprop hElen hEnd hElen' h1
        induction E with
        | nil => exact absurd he List.not_mem_nil
        | cons z E ih =>
          rcases List.mem_cons.1 he with rfl | he
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih he))
      exact ⟨(hEmem _).1 h1, (hEmem _).1 h2⟩
    have hOprop : ∀ q ∈ O, v' q ≠ 0 ∧ colorOf w1 w2 (rowOf q.val) ≠ d := by
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact ⟨mem_supp.1 h1, h2⟩
    -- the row of an event is an outside row with events
    have hErow : ∀ e ∈ E, rowOf e.1 < (mkPrep f sec).P ∧ colorOf w1 w2 (rowOf e.1) ≠ d ∧ 0 < m' (rowOf e.1) := by
      intro e he
      obtain ⟨⟨q, hqO, hq⟩, -⟩ := hEO e he
      obtain ⟨hv, hcol⟩ := hOprop q hqO
      rw [← hq]
      refine ⟨(hrowQ q.val q.isLt).1, hcol, ?_⟩
      have h1 : q ∈ supp v' ∩ primN (rowOf q.val) :=
        Finset.mem_inter.2 ⟨mem_supp.2 hv, mem_rowSet.2 (hrowQ q.val q.isLt).2⟩
      have h2 := Finset.card_pos.2 ⟨q, h1⟩
      have h3 := hm'2 (rowOf q.val)
      omega
    have hrotout : ∀ t, t < (mkPrep f sec).P → colorOf w1 w2 t ≠ d → 0 < m' t → rot t ∈ out := by
      intro t ht hcol hpos
      rw [hout, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h => hcol ((hmain0 t ht).1 h), by rw [← hm'rot t ht]; exact hpos⟩
    -- the block
    have hpc' : (mkCtx f W sec).planeChars pl = (w1, w2) := rfl
    apply block_sound hin hd4 hBmem hBbad hlog' hwt' (E := E)
    all_goals try simp only [hpc']
    · -- main part in the block
      intro q hq hcol
      apply hSB
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_range.2 (hrowQ q.val q.isLt).1, hcol, ?_⟩
      have h1 : q ∈ supp v' ∩ primN (rowOf q.val) :=
        Finset.mem_inter.2 ⟨mem_supp.2 hq, mem_rowSet.2 (hrowQ q.val q.isLt).2⟩
      have h2 := Finset.card_pos.2 ⟨q, h1⟩
      have h3 := hm'2 (rowOf q.val)
      show 0 < m' (rowOf q.val)
      omega
    · intro e he
      obtain ⟨hne, hn1, hn2, hrr⟩ := hEprop e he
      obtain ⟨⟨q1, hq1O, hq1⟩, ⟨q2, hq2O, hq2⟩⟩ := hEO e he
      obtain ⟨hv1, hc1⟩ := hOprop q1 hq1O
      obtain ⟨hv2, -⟩ := hOprop q2 hq2O
      refine ⟨hne, hn1, hn2, hrr, by rw [← hq1]; exact hc1, ?_, ?_⟩
      · rw [← hq1, xAt_val]; exact hv1
      · rw [← hq2, xAt_val]; exact hv2
    · exact hEnd
    · intro q hq hcol
      exact (hEmem q.val).2 ⟨q, Finset.mem_filter.2 ⟨mem_supp.2 hq, hcol⟩, rfl⟩
    · -- the shape of the part
      rcases hpk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, hcard3⟩
      · left; exact ⟨rfl, by omega⟩
      · right; left
        refine ⟨rfl, by omega, ?_⟩
        intro e he e' he'
        obtain ⟨ht, hcol, hpos⟩ := hErow e he
        obtain ⟨ht', hcol', hpos'⟩ := hErow e' he'
        rcases hshape with h1 | ⟨-, hsame⟩ | ⟨h1, -⟩
        · omega
        · exact (hrel' _ _ ht ht').1 (hsame _ (hrotout _ ht hcol hpos) _ (hrotout _ ht' hcol' hpos'))
        · omega
      · right; right
        refine ⟨rfl, by omega, ?_⟩
        have hinj : ∀ t ∈ out, ∀ t' ∈ out, coset t = coset t' → t = t' := by
          rcases hshape with h1 | ⟨h1, -⟩ | ⟨-, -, hi⟩
          · omega
          · omega
          · exact hi
        -- every row of `out` carries exactly one event
        have hone : ∀ s ∈ out, m s = 1 := by
          intro s hs
          have hpos : ∀ t ∈ out, 1 ≤ m t := by
            intro t ht; rw [hout, Finset.mem_filter] at ht; exact ht.2.2
          have h1 := Finset.sum_erase_add out m hs
          have h2 : (out.erase s).card ≤ ∑ t ∈ out.erase s, m t := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun t ht => hpos t (Finset.mem_of_mem_erase ht)
          rw [Finset.card_erase_of_mem hs, hcard3] at h2
          have := hpos s hs
          omega
        apply List.Nodup.map_on _ (evQ_nodup_list hEnd)
        intro e he e' he' hcolEq
        by_contra hne
        obtain ⟨ht, hcol, hpos⟩ := hErow e he
        obtain ⟨ht', hcol', hpos'⟩ := hErow e' he'
        have hrr : rot (rowOf e.1) = rot (rowOf e'.1) :=
          hinj _ (hrotout _ ht hcol hpos) _ (hrotout _ ht' hcol' hpos') ((hrel' _ _ ht ht').2 hcolEq)
        have hrow : rowOf e.1 = rowOf e'.1 := by
          have := congrArg Fin.val hrr
          exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' jj this) ht ht'
        -- four qubits of `O` in one row
        obtain ⟨d1, d2, d3, d4⟩ := evQ_disj hEnd e he e' he' hne
        obtain ⟨hne1, -, -, hrr1⟩ := hEprop e he
        obtain ⟨hne2, -, -, hrr2⟩ := hEprop e' he'
        obtain ⟨⟨q1, hq1O, hq1⟩, ⟨q2, hq2O, hq2⟩⟩ := hEO e he
        obtain ⟨⟨q3, hq3O, hq3⟩, ⟨q4, hq4O, hq4⟩⟩ := hEO e' he'
        set t := rowOf e.1 with ht0
        have hin : ∀ q, q ∈ ({q1, q2, q3, q4} : Finset (Fin f.n)) → q ∈ O ∩ primN t := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact Finset.mem_inter.2 ⟨hq1O, mem_rowSet.2 (by
              rw [show q.val = e.1 from hq1]; have := (hrowQ e.1 (by rw [← hq1]; exact q.isLt)).2
              exact this)⟩
          · exact Finset.mem_inter.2 ⟨hq2O, mem_rowSet.2 (by
              rw [show q.val = e.2 from hq2, hrr1]
              exact (hrowQ e.2 (by rw [← hq2]; exact q.isLt)).2)⟩
          · exact Finset.mem_inter.2 ⟨hq3O, mem_rowSet.2 (by
              rw [show q.val = e'.1 from hq3, hrow]
              exact (hrowQ e'.1 (by rw [← hq3]; exact q.isLt)).2)⟩
          · exact Finset.mem_inter.2 ⟨hq4O, mem_rowSet.2 (by
              rw [show q.val = e'.2 from hq4, hrow, hrr2]
              exact (hrowQ e'.2 (by rw [← hq4]; exact q.isLt)).2)⟩
        have h4 : ({q1, q2, q3, q4} : Finset (Fin f.n)).card = 4 := by
          have n12 : q1 ≠ q2 := fun h => hne1 (by rw [← hq1, ← hq2, h])
          have n13 : q1 ≠ q3 := fun h => d1 (by rw [← hq1, ← hq3, h])
          have n14 : q1 ≠ q4 := fun h => d2 (by rw [← hq1, ← hq4, h])
          have n23 : q2 ≠ q3 := fun h => d3 (by rw [← hq2, ← hq3, h])
          have n24 : q2 ≠ q4 := fun h => d4 (by rw [← hq2, ← hq4, h])
          have n34 : q3 ≠ q4 := fun h => hne2 (by rw [← hq3, ← hq4, h])
          rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
            Finset.card_insert_of_notMem (by simp [n23, n24]),
            Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
        have h5 := Finset.card_le_card hin
        rw [h4, hOrow t ht, if_pos hcol] at h5
        have h6 := hm'2 t
        have h7 := hone _ (hrotout _ ht hcol hpos)
        rw [← hm'rot t ht] at h7
        omega
  rcases hpart3 with h | h | ⟨h, h'⟩
  · exact cont 0 (by decide) (by rw [show tOf W 0 = W / 2 from rfl]; omega) (by simp)
      (Or.inl ⟨rfl, h⟩)
  · exact cont 1 (by decide) (by rw [show tOf W 1 = W / 2 - 2 from rfl]; omega) (by simp; omega)
      (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact cont 2 (by decide) (by rw [show tOf W 2 = W / 2 - 3 from rfl]; omega) (by simp; omega)
      (Or.inr (Or.inr ⟨rfl, h, h'⟩))

/-- **Soundness of the checker.**  If the input test of sector `sec` and every job of the sector
at cutoff `W ≤ 28` return `true`, the sector has no nontrivial logical operator of weight `≤ W`. -/
theorem check21_sound (f : CodeFile) (W : ℕ) (sec : Sec) (hW : W ≤ 28)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    ∀ v, (Sector.ofChecks (checks f sec) (stabs f sec) (check21_comm hin)).IsLogical v →
      W < wt v := by
  classical
  intro v hlog
  by_contra hlt
  have hwt : wt v ≤ W := Nat.le_of_not_lt hlt
  obtain ⟨hc, hscol, hprim, hshift, hlamOK, hplanes⟩ := checkInput_parts hin
  obtain ⟨hP0, hPR, hrowOf, hrowQ⟩ := prim_facts hprim
  have hker : v ∈ kerOf (fun i : Fin (hRows f sec).length =>
      rowSet f.n ((hRows f sec).get i)) := hlog.1
  set primF : Fin (mkPrep f sec).P → Finset (Fin f.n) :=
    fun t => rowSet f.n (rowAt (hRows f sec) t.val) with hprimF
  have hpart : ∀ q : Fin f.n, ∃! t, q ∈ primF t := by
    intro q
    refine ⟨⟨(mkPrep f sec).rowOf.getD q.val 0, (hrowQ q.val q.isLt).1⟩,
      mem_rowSet.2 (hrowQ q.val q.isLt).2, ?_⟩
    intro t ht
    exact Fin.ext (hrowOf t.val t.isLt q.val (mem_rowSet.1 ht)).symm
  have hL : ∀ t, Even (supp v ∩ primF t).card := by
    intro t
    have := even_card_of_parity (parity_rowAt hker t.val)
    rwa [Finset.inter_comm] at this
  have hne : (supp v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hlog.ne_zero (eq_zero_of_supp_eq_empty h)
  obtain ⟨a₁, a₂, c₁, c₂, g1, g2, g12, coset, m, out, hcoset, hm, hout, hshape⟩ :=
    flat_shape primF hpart (fun t i => bz (((mkPrep f sec).lam.getD t.val 0).testBit i.val))
      (supp v) hL hne (by unfold wt at hwt; omega)
  have hne12 : vecNat a₁ 11 ≠ vecNat a₂ 11 := fun h => g12 (vecNat_inj h)
  rcases Nat.lt_or_gt_of_ne hne12 with h12 | h12
  · exact geom_core hin hW hjobs hlog hwt g1 h12 hcoset hm hout hshape
  · -- the two functionals in the other order
    have hcoset' : ∀ t, Prod.swap (coset t) =
        (Code21.aff a₂ c₂ (fun i => bz (((mkPrep f sec).lam.getD t.val 0).testBit i.val)),
         Code21.aff a₁ c₁ (fun i => bz (((mkPrep f sec).lam.getD t.val 0).testBit i.val))) := by
      intro t; rw [hcoset]; rfl
    have hsw0 : ∀ t, (Prod.swap (coset t) ≠ 0) ↔ (coset t ≠ 0) := by
      intro t; constructor
      · intro h h'; apply h; rw [h']; rfl
      · intro h h'; apply h; have := congrArg Prod.swap h'; simpa using this
    have hout' : out = univ.filter fun t => Prod.swap (coset t) ≠ 0 ∧ 0 < m t := by
      rw [hout]; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsw0]
    have hsweq : ∀ t t', Prod.swap (coset t) = Prod.swap (coset t') ↔ coset t = coset t' :=
      fun t t' => Prod.swap_inj
    refine geom_core (coset := fun t => Prod.swap (coset t)) hin hW hjobs hlog hwt g2 h12 hcoset' hm hout' ?_
    rcases hshape with h | ⟨h, h'⟩ | ⟨h, h', h''⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, fun t ht t' ht' => (hsweq t t').2 (h' t ht t' ht')⟩)
    · exact Or.inr (Or.inr ⟨h, h', fun t ht t' ht' hh => h'' t ht t' ht' ((hsweq t t').1 hh)⟩)

/-- The same as an exclusion statement (`Sector.Excluded`). -/
theorem check21_excluded (f : CodeFile) (W : ℕ) (sec : Sec) (hW : W ≤ 28)
    (hin : checkInput f sec = true)
    (hjobs : ∀ j, j < numJobs f W sec → checkJob f W sec j = true) :
    (Sector.ofChecks (checks f sec) (stabs f sec) (check21_comm hin)).Excluded W :=
  check21_sound f W sec hW hin hjobs

end QEDVerify.Check21

/-! ## Axiom audit -/

#print axioms QEDVerify.Check21.check21_comm
#print axioms QEDVerify.Check21.check21_sound
#print axioms QEDVerify.Check21.check21_excluded
