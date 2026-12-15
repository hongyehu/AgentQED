/-
Soundness of `check06v2`, part 1: the torus translations are symmetries.

* arithmetic of `trQ` (composition, identity, inverse, the block is kept);
* `autG f sec`: the permutations of the qubits that map the set of syndrome rows onto itself and
  the set of stabilizer rows onto itself and keep the weight on the first half.  This is the group
  handed to `Code06.exists_lexMin_rooted_cubic`; it contains the powers of the fibre shift of
  generation 1 (`shiftG_subset_autG`) and, when `torusOK` holds, every torus translation
  (`exists_autG_trQ`).
-/
import QEDVerify.Check06v2Def
import QEDVerify.Check06Input
import QEDVerify.Check06Shift

namespace QEDVerify.Check06v2

open Finset QEDVerify QEDVerify.Code06 QEDVerify.Check06

/-! ### Arithmetic of the torus translations -/

/-- Block, row and column of `B·(a·b) + i·b + j`. -/
theorem coords {a b : ℕ} (hb : 0 < b) (B i j : ℕ) (hi : i < a) (hj : j < b) :
    (B * (a * b) + i * b + j) / (a * b) = B ∧
    (B * (a * b) + i * b + j) % (a * b) / b = i ∧
    (B * (a * b) + i * b + j) % (a * b) % b = j := by
  have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hM : 0 < a * b := Nat.mul_pos ha hb
  have hlt : i * b + j < a * b := by
    have h1 : i * b + j < i * b + b := Nat.add_lt_add_left hj _
    have h2 : i * b + b = (i + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    have h3 : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    omega
  have e : B * (a * b) + i * b + j = a * b * B + (i * b + j) := by
    rw [Nat.add_assoc, Nat.mul_comm B (a * b)]
  have h2 : (B * (a * b) + i * b + j) % (a * b) = i * b + j := by
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [h2, Nat.mul_comm i b, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
  · rw [h2, Nat.mul_comm i b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem trQ_unfold (a b di dj q : ℕ) :
    trQ a b di dj q =
      q / (a * b) * (a * b) + (q % (a * b) / b + di) % a * b + (q % (a * b) % b + dj) % b := rfl

/-- A translation keeps the block. -/
theorem trQ_div {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (di dj q : ℕ) :
    trQ a b di dj q / (a * b) = q / (a * b) := by
  rw [trQ_unfold]
  exact (coords hb _ _ _ (Nat.mod_lt _ ha) (Nat.mod_lt _ hb)).1

/-- Translations compose by adding the offsets. -/
theorem trQ_trQ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d1 e1 d2 e2 q : ℕ) :
    trQ a b d1 e1 (trQ a b d2 e2 q) = trQ a b (d2 + d1) (e2 + e1) q := by
  obtain ⟨h1, h2, h3⟩ := coords (a := a) hb (q / (a * b)) ((q % (a * b) / b + d2) % a)
    ((q % (a * b) % b + e2) % b) (Nat.mod_lt _ ha) (Nat.mod_lt _ hb)
  rw [← trQ_unfold] at h1 h2 h3
  rw [trQ_unfold a b d1 e1, h1, h2, h3, Nat.mod_add_mod, Nat.mod_add_mod, trQ_unfold a b (d2 + d1),
    Nat.add_assoc (q % (a * b) / b), Nat.add_assoc (q % (a * b) % b)]

/-- The translation by `(0, 0)` is the identity. -/
theorem trQ_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : ℕ) : trQ a b 0 0 q = q := by
  have hi : q % (a * b) / b < a :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b a]; exact Nat.mod_lt _ (Nat.mul_pos ha hb))
  have hj : q % (a * b) % b < b := Nat.mod_lt _ hb
  rw [trQ_unfold, Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
    Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod']

/-- Only the offsets modulo `a` and `b` matter. -/
theorem trQ_congr {a b d d' e e' : ℕ} (hd : d % a = d' % a) (he : e % b = e' % b) (q : ℕ) :
    trQ a b d e q = trQ a b d' e' q := by
  have h1 : (q % (a * b) / b + d) % a = (q % (a * b) / b + d') % a := by
    rw [Nat.add_mod, hd, ← Nat.add_mod]
  have h2 : (q % (a * b) % b + e) % b = (q % (a * b) % b + e') % b := by
    rw [Nat.add_mod, he, ← Nat.add_mod]
  rw [trQ_unfold, trQ_unfold, h1, h2]

/-- Offsets that add up to multiples of `a` and `b` give inverse translations. -/
theorem trQ_cancel {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {d1 e1 d2 e2 : ℕ}
    (hd : (d2 + d1) % a = 0) (he : (e2 + e1) % b = 0) (q : ℕ) :
    trQ a b d1 e1 (trQ a b d2 e2 q) = q := by
  have h1 : (d2 + d1) % a = 0 % a := by rw [hd, Nat.zero_mod]
  have h2 : (e2 + e1) % b = 0 % b := by rw [he, Nat.zero_mod]
  rw [trQ_trQ ha hb, trQ_congr h1 h2, trQ_zero ha hb]

/-- One more step along the rows. -/
theorem trQ_succ_row {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (di q : ℕ) :
    trQ a b 1 0 (trQ a b di 0 q) = trQ a b (di + 1) 0 q :=
  trQ_trQ ha hb 1 0 di 0 q

/-- One more step along the columns. -/
theorem trQ_succ_col {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (di dj q : ℕ) :
    trQ a b 0 1 (trQ a b di dj q) = trQ a b di (dj + 1) q :=
  trQ_trQ ha hb 0 1 di dj q

/-- A translation maps `{q < N}` to itself when the block length divides `N`. -/
theorem trQ_lt_iff {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (hdvd : a * b ∣ N) (di dj q : ℕ) :
    trQ a b di dj q < N ↔ q < N := by
  obtain ⟨c, rfl⟩ := hdvd
  have hM : 0 < a * b := Nat.mul_pos ha hb
  have key : ∀ x : ℕ, x < a * b * c ↔ x / (a * b) < c := by
    intro x
    rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm c (a * b)]
  rw [key, key, trQ_div ha hb]

theorem add_sub_mod_self {a : ℕ} (ha : 0 < a) (d : ℕ) : (d + (a - d % a)) % a = 0 := by
  have h2 := Nat.mod_lt d ha
  have h3 := Nat.div_add_mod d a
  have h4 : d + (a - d % a) = a * (d / a + 1) := by
    rw [Nat.mul_succ]
    omega
  rw [h4, Nat.mul_mod_right]

/-- The translation by `(d, e)` as a permutation of `Fin N`, with its inverse given by offsets
`(d', e')` such that `d + d'` and `e + e'` are multiples of `a` and `b`. -/
theorem exists_perm_trQ {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hdvd : a * b ∣ N)
    (d e d' e' : ℕ) (hd : (d + d') % a = 0) (he : (e + e') % b = 0) :
    ∃ σ : Equiv.Perm (Fin N), (∀ q : Fin N, (σ q).val = trQ a b d e q.val) ∧
      (∀ q : Fin N, (σ.symm q).val = trQ a b d' e' q.val) := by
  have hlt : ∀ (x y : ℕ) (q : Fin N), trQ a b x y q.val < N := fun x y q =>
    (trQ_lt_iff ha hb hdvd x y q.val).2 q.isLt
  have hd' : (d' + d) % a = 0 := by rw [Nat.add_comm]; exact hd
  have he' : (e' + e) % b = 0 := by rw [Nat.add_comm]; exact he
  exact ⟨{ toFun := fun q => ⟨trQ a b d e q.val, hlt d e q⟩
           invFun := fun q => ⟨trQ a b d' e' q.val, hlt d' e' q⟩
           left_inv := fun q => Fin.ext (trQ_cancel ha hb hd he q.val)
           right_inv := fun q => Fin.ext (trQ_cancel ha hb hd' he' q.val) },
    fun _ => rfl, fun _ => rfl⟩

/-! ### Row sets under a permutation given on the qubit numbers -/

theorem mapsRows_refl {Q : Type*} [Fintype Q] [DecidableEq Q] {κ : Type*}
    (H : κ → Finset Q) : MapsRows (Equiv.refl Q) H H := by
  have key : ∀ s : Finset Q, s = s.map (Equiv.refl Q).toEmbedding := by
    intro s
    ext q
    rw [Finset.mem_map_equiv]
    rfl
  exact ⟨fun k => ⟨k, key _⟩, fun i => ⟨i, key _⟩⟩

theorem mapsRows_trans {Q : Type*} [Fintype Q] [DecidableEq Q] {κ : Type*}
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
theorem rowSet_map {N : ℕ} {g : ℕ → ℕ} {σ : Equiv.Perm (Fin N)}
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

/-- A permutation that acts as `g` on the qubit numbers, with inverse acting as `g'`, maps the
row set onto itself when the list of rows is closed under `g` and under `g'`. -/
theorem mapsRows_of_closed {N : ℕ} {L : List (List ℕ)} {g g' : ℕ → ℕ}
    (hlt : ∀ r ∈ L, ∀ q ∈ r, q < N)
    (hs : ∀ r ∈ L, ∃ r' ∈ L, ∀ x, x ∈ r' ↔ x ∈ r.map g)
    (hu : ∀ r ∈ L, ∃ r' ∈ L, ∀ x, x ∈ r' ↔ x ∈ r.map g')
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ q, (σ q).val = g q.val)
    (hσ' : ∀ q, (σ.symm q).val = g' q.val) :
    MapsRows σ (rowsOf N L) (rowsOf N L) := by
  constructor
  · intro k
    obtain ⟨r', hr', h⟩ := hs _ (List.get_mem L k)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr'
    refine ⟨i, ?_⟩
    show rowSet N (L.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hi]
    exact rowSet_map hσ (hlt _ (List.get_mem L k)) h
  · intro i
    obtain ⟨r', hr', h⟩ := hu _ (List.get_mem L i)
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hr'
    refine ⟨k, ?_⟩
    show rowSet N (L.get i) = (rowSet N (L.get k)).map σ.toEmbedding
    rw [hk, rowSet_map hσ' (hlt _ (List.get_mem L i)) h]
    exact (map_symm_map σ.symm _).symm

theorem two_le_card_rowSet {N : ℕ} {l : List ℕ} (hlt : ∀ q ∈ l, q < N) (hnd : l.Nodup)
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

/-! ### The group of symmetries -/

/-- The symmetries used by generation 2: the permutations of the qubits that map the set of
syndrome rows onto itself, the set of stabilizer rows onto itself, and keep the weight on the
first half (the tie-break of the cost). -/
def autG (f : CodeFile) (sec : Sec) : Set (Equiv.Perm (Fin f.n)) :=
  {σ | MapsRows σ (rowsC f sec) (rowsC f sec) ∧ MapsRows σ (rowsS f sec) (rowsS f sec) ∧
    ∀ x : Fin f.n → ZMod 2,
      Sector.blockWt (halfSet f) (permute σ x) = Sector.blockWt (halfSet f) x}

theorem refl_mem_autG (f : CodeFile) (sec : Sec) : Equiv.refl (Fin f.n) ∈ autG f sec :=
  ⟨mapsRows_refl _, mapsRows_refl _, fun _ => rfl⟩

theorem autG_trans {f : CodeFile} {sec : Sec} {σ τ : Equiv.Perm (Fin f.n)}
    (hσ : σ ∈ autG f sec) (hτ : τ ∈ autG f sec) : σ.trans τ ∈ autG f sec := by
  refine ⟨mapsRows_trans hσ.1 hτ.1, mapsRows_trans hσ.2.1 hτ.2.1, fun x => ?_⟩
  have e : permute (σ.trans τ) x = permute τ (permute σ x) := rfl
  rw [e, hτ.2.2, hσ.2.2]

/-- The powers of the fibre shift of generation 1 belong to the group. -/
theorem shiftG_subset_autG {f : CodeFile} {sec : Sec} (hin : InputOK f sec)
    {σ : Equiv.Perm (Fin f.n)} (hσ : σ ∈ shiftG f sec) : σ ∈ autG f sec :=
  ⟨shiftG_mapsRowsC hin hσ, shiftG_mapsRowsS hin hσ, shiftG_blockWt hin σ hσ⟩

theorem autG_isAut {f : CodeFile} {sec : Sec} (hin : InputOK f sec) :
    ∀ σ ∈ autG f sec, (sectorOf f sec hin.comm).IsAut σ := by
  intro σ hσ
  exact isAut_of_mapsRows (rowsC f sec) (rowsS f sec) hin.comm σ hσ.1 hσ.2.1

theorem autG_blockWt {f : CodeFile} {sec : Sec} :
    ∀ σ ∈ autG f sec, ∀ x : Fin f.n → ZMod 2,
      Sector.blockWt (halfSet f) (permute σ x) = Sector.blockWt (halfSet f) x :=
  fun _ hσ => hσ.2.2

theorem autG_permutesRows {f : CodeFile} {sec : Sec} (hin : InputOK f sec) :
    ∀ σ ∈ autG f sec, PermutesRows (rowsC f sec) σ := by
  intro σ hσ
  have h2 : ∀ i, 2 ≤ (rowsC f sec i).card := by
    intro i
    have hmem := List.get_mem (checks f sec) i
    exact two_le_card_rowSet (hin.row_lt _ hmem) (hin.row_nodup _ hmem) (hin.row_two _ hmem)
  exact permutesRows_of_mapsRows (rows_injective_of_squareFree hin.squareFree h2) hσ.1

/-! ### What `torusOK` establishes -/

/-- The facts about the torus shape `(a, b)` that `torusOK` tests on the file. -/
structure TorusOK (f : CodeFile) (sec : Sec) (a b : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  dvd : a * b ∣ f.n
  dvd_half : a * b ∣ f.n / 2
  c10 : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b 1 0)
  c10' : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b (a - 1) 0)
  c01 : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b 0 1)
  c01' : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b 0 (b - 1))
  s10 : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b 1 0)
  s10' : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b (a - 1) 0)
  s01 : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b 0 1)
  s01' : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b 0 (b - 1))

theorem torusOK_spec {f : CodeFile} {sec : Sec} {a b : ℕ} (h : torusOK f sec a b = true) :
    TorusOK f sec a b := by
  simp only [torusOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hd⟩, hd2⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact
    { a_pos := ha
      b_pos := hb
      dvd := Nat.dvd_of_mod_eq_zero hd
      dvd_half := Nat.dvd_of_mod_eq_zero hd2
      c10 := rowsClosed_spec h1
      c10' := rowsClosed_spec h2
      c01 := rowsClosed_spec h3
      c01' := rowsClosed_spec h4
      s10 := rowsClosed_spec h5
      s10' := rowsClosed_spec h6
      s01 := rowsClosed_spec h7
      s01' := rowsClosed_spec h8 }

section Translations

variable {f : CodeFile} {sec : Sec} {a b : ℕ}

/-- A permutation that acts as a tested translation, with inverse the tested inverse, is in the
group. -/
theorem mem_autG_of_closed (hin : InputOK f sec) (ht : TorusOK f sec a b) {d e d' e' : ℕ}
    (hC : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b d e))
    (hC' : ∀ r ∈ checks f sec, ∃ r' ∈ checks f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b d' e'))
    (hS : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b d e))
    (hS' : ∀ r ∈ stabs f sec, ∃ r' ∈ stabs f sec, ∀ x, x ∈ r' ↔ x ∈ r.map (trQ a b d' e'))
    {σ : Equiv.Perm (Fin f.n)} (hσ : ∀ q, (σ q).val = trQ a b d e q.val)
    (hσ' : ∀ q, (σ.symm q).val = trQ a b d' e' q.val) : σ ∈ autG f sec := by
  refine ⟨mapsRows_of_closed hin.row_lt hC hC' hσ hσ', mapsRows_of_closed hin.stab_lt hS hS' hσ hσ',
    fun x => ?_⟩
  refine blockWt_permute (fun q => ?_) x
  simp only [halfSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hσ q]
  exact trQ_lt_iff ht.a_pos ht.b_pos ht.dvd_half d e q.val

/-- Every permutation that acts as the translation by `(di, 0)` is in the group. -/
theorem mem_autG_row (hin : InputOK f sec) (ht : TorusOK f sec a b) :
    ∀ (di : ℕ) (σ : Equiv.Perm (Fin f.n)), (∀ q, (σ q).val = trQ a b di 0 q.val) →
      σ ∈ autG f sec := by
  have ha := ht.a_pos
  have hb := ht.b_pos
  intro di
  induction di with
  | zero =>
    intro σ hσ
    have e : σ = Equiv.refl _ :=
      Equiv.ext fun q => Fin.ext ((hσ q).trans (trQ_zero ha hb q.val))
    rw [e]
    exact refl_mem_autG f sec
  | succ di ih =>
    intro σ hσ
    obtain ⟨σa, hσa, -⟩ := exists_perm_trQ (N := f.n) ha hb ht.dvd di 0 (a - di % a) 0
      (add_sub_mod_self ha di) (Nat.zero_mod b)
    obtain ⟨σg, hσg, hσg'⟩ := exists_perm_trQ (N := f.n) ha hb ht.dvd 1 0 (a - 1) 0
      (by rw [show 1 + (a - 1) = a from by omega, Nat.mod_self]) (Nat.zero_mod b)
    have hg : σg ∈ autG f sec := mem_autG_of_closed hin ht ht.c10 ht.c10' ht.s10 ht.s10' hσg hσg'
    have e : σ = σa.trans σg := by
      refine Equiv.ext fun q => Fin.ext ?_
      show (σ q).val = (σg (σa q)).val
      rw [hσ q, hσg, hσa, trQ_succ_row ha hb]
    rw [e]
    exact autG_trans (ih σa hσa) hg

/-- Every permutation that acts as a torus translation is in the group. -/
theorem mem_autG_trQ (hin : InputOK f sec) (ht : TorusOK f sec a b) (di : ℕ) :
    ∀ (dj : ℕ) (σ : Equiv.Perm (Fin f.n)), (∀ q, (σ q).val = trQ a b di dj q.val) →
      σ ∈ autG f sec := by
  have ha := ht.a_pos
  have hb := ht.b_pos
  intro dj
  induction dj with
  | zero => exact mem_autG_row hin ht di
  | succ dj ih =>
    intro σ hσ
    obtain ⟨σa, hσa, -⟩ := exists_perm_trQ (N := f.n) ha hb ht.dvd di dj (a - di % a) (b - dj % b)
      (add_sub_mod_self ha di) (add_sub_mod_self hb dj)
    obtain ⟨σg, hσg, hσg'⟩ := exists_perm_trQ (N := f.n) ha hb ht.dvd 0 1 0 (b - 1)
      (Nat.zero_mod a) (by rw [show 1 + (b - 1) = b from by omega, Nat.mod_self])
    have hg : σg ∈ autG f sec := mem_autG_of_closed hin ht ht.c01 ht.c01' ht.s01 ht.s01' hσg hσg'
    have e : σ = σa.trans σg := by
      refine Equiv.ext fun q => Fin.ext ?_
      show (σ q).val = (σg (σa q)).val
      rw [hσ q, hσg, hσa, trQ_succ_col ha hb]
    rw [e]
    exact autG_trans (ih σa hσa) hg

/-- **The torus translations are symmetries.**  For every offset `(di, dj)` there is a member of
the group that acts as the translation on the qubit numbers. -/
theorem exists_autG_trQ (hin : InputOK f sec) (ht : TorusOK f sec a b) (di dj : ℕ) :
    ∃ σ ∈ autG f sec, ∀ q : Fin f.n, (σ q).val = trQ a b di dj q.val := by
  obtain ⟨σ, hσ, -⟩ := exists_perm_trQ (N := f.n) ht.a_pos ht.b_pos ht.dvd di dj
    (a - di % a) (b - dj % b) (add_sub_mod_self ht.a_pos di) (add_sub_mod_self ht.b_pos dj)
  exact ⟨σ, mem_autG_trQ hin ht di dj σ hσ, hσ⟩

end Translations

end QEDVerify.Check06v2

#print axioms QEDVerify.Check06v2.exists_autG_trQ
#print axioms QEDVerify.Check06v2.shiftG_subset_autG
#print axioms QEDVerify.Check06v2.autG_trans
