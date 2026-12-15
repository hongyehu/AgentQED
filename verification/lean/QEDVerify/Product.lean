/-
Hypergraph-product argument (code3, code5).

Qubits are two blocks, written as matrices `U : I × J'` and `V : I' × J`.  With classical
check matrices `A : I' × I` and `B : J × J'` over GF(2):

  zero syndrome:   A U + V B = 0
  stabilizers:     (U, V) = (S B, A S)   for some `S : I × J`.

For `c ∈ ker B` the vector `U c` lies in `ker A`, has weight at most the weight of `U`, and
vanishes on stabilizers; for `h` in the left kernel of `A` the vector `h V` lies in the left
kernel of `B`, has weight at most the weight of `V`, and vanishes on stabilizers.
`exists_stabilizer_of_projections_vanish` shows these projections detect every logical;
`min_le_weight_of_logical` is the resulting distance bound

  weight(U) + weight(V) ≥ min( d(ker A), d(left kernel of B) ).

The two classical minimum weights are computed by the agent's program by exhaustive
enumeration; they enter here as hypotheses.
-/
import QEDVerify.Basic

namespace QEDVerify.Product

open Matrix Finset

/-! ### A generalized inverse over a field -/

section GenInv

variable {F : Type*} [Field F] {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- Every matrix over a field has a generalized inverse `G` with `A G A = A`. -/
theorem exists_genInv (A : Matrix m n F) : ∃ G : Matrix n m F, A * G * A = A := by
  let f : (n → F) →ₗ[F] (m → F) := Matrix.toLin' A
  obtain ⟨h, hh⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend h
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply]
  have h1 : g (f x) = h (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  have h2 : f.rangeRestrict (h (f.rangeRestrict x)) = f.rangeRestrict x :=
    LinearMap.congr_fun hh (f.rangeRestrict x)
  have h3 : f (h (f.rangeRestrict x)) = f x := congrArg Subtype.val h2
  show f (g (f x)) = f x
  rw [h1, h3]

/-- If `U` kills the kernel of `B` and `B G B = B`, then `U G B = U`. -/
theorem mul_genInv_mul_of_ker_le {B : Matrix m n F} {G : Matrix n m F} (hG : B * G * B = B)
    {U : Matrix k n F} (hU : ∀ c, B *ᵥ c = 0 → U *ᵥ c = 0) : U * G * B = U := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  have h1 : B *ᵥ (G *ᵥ (B *ᵥ x) - x) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG, sub_self]
  have h2 := hU _ h1
  rw [Matrix.mulVec_sub, sub_eq_zero] at h2
  rw [← h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- If `U` kills the kernel of `B`, then `U` factors through `B`. -/
theorem exists_factor_of_ker_le (B : Matrix m n F) (U : Matrix k n F)
    (hU : ∀ c, B *ᵥ c = 0 → U *ᵥ c = 0) : ∃ S : Matrix k m F, U = S * B := by
  obtain ⟨G, hG⟩ := exists_genInv B
  exact ⟨U * G, (mul_genInv_mul_of_ker_le hG hU).symm⟩

/-- Row version: if `R` is killed by the left kernel of `A` and `A G A = A`, then
`A G R = R`. -/
theorem mul_genInv_mul_of_leftKer_le {A : Matrix m n F} {G : Matrix n m F}
    (hG : A * G * A = A) {R : Matrix m k F} (hR : ∀ h, h ᵥ* A = 0 → h ᵥ* R = 0) :
    A * G * R = R := by
  have hG' : Aᵀ * Gᵀ * Aᵀ = Aᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc, hG]
  have hR' : ∀ c, Aᵀ *ᵥ c = 0 → Rᵀ *ᵥ c = 0 := by
    intro c hc
    rw [Matrix.mulVec_transpose] at hc ⊢
    exact hR c hc
  have h := mul_genInv_mul_of_ker_le hG' hR'
  have h2 := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc] at h2
  exact h2

end GenInv

/-! ### The product code -/

section HGP

variable {I I' J J' : Type*} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
  [DecidableEq I] [DecidableEq I'] [DecidableEq J] [DecidableEq J']

/-- `(S B, A S)` always has zero syndrome. -/
theorem stabilizer_is_cycle (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    (S : Matrix I J (ZMod 2)) : A * (S * B) + (A * S) * B = 0 := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply]
  exact zmod2_add_self _

/-- **Projections detect every logical.**  A zero-syndrome pair `(U, V)` all of whose
projections `U c` (`c ∈ ker B`) and `h V` (`h A = 0`) vanish is a stabilizer. -/
theorem exists_stabilizer_of_projections_vanish (A : Matrix I' I (ZMod 2))
    (B : Matrix J J' (ZMod 2)) (U : Matrix I J' (ZMod 2)) (V : Matrix I' J (ZMod 2))
    (hcyc : A * U + V * B = 0)
    (hU : ∀ c, B *ᵥ c = 0 → U *ᵥ c = 0)
    (hV : ∀ h, h ᵥ* A = 0 → h ᵥ* V = 0) :
    ∃ S : Matrix I J (ZMod 2), U = S * B ∧ V = A * S := by
  obtain ⟨S₀, hS₀⟩ := exists_factor_of_ker_le B U hU
  obtain ⟨G, hG⟩ := exists_genInv A
  have char2 : ∀ M : Matrix I' J (ZMod 2), M + M = 0 := by
    intro M; ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact zmod2_add_self _
  have char2' : ∀ M : Matrix I' J' (ZMod 2), M + M = 0 := by
    intro M; ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact zmod2_add_self _
  -- R = V + A S₀ is killed by B on the right and by the left kernel of A
  have hRB : (V + A * S₀) * B = 0 := by
    rw [Matrix.add_mul, Matrix.mul_assoc, ← hS₀, add_comm]
    exact hcyc
  have hR : ∀ h, h ᵥ* A = 0 → h ᵥ* (V + A * S₀) = 0 := by
    intro h hh
    rw [Matrix.vecMul_add, hV h hh, ← Matrix.vecMul_vecMul, hh, Matrix.zero_vecMul, add_zero]
  have hAGR : A * G * (V + A * S₀) = V + A * S₀ := mul_genInv_mul_of_leftKer_le hG hR
  refine ⟨S₀ + G * (V + A * S₀), ?_, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc G, hRB, Matrix.mul_zero, add_zero]
    exact hS₀
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, hAGR, add_comm V, ← add_assoc, char2, zero_add]

/-- Number of nonzero entries of a matrix. -/
def mwt {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (ZMod 2)) : ℕ :=
  (univ.filter fun p : m × n => M p.1 p.2 ≠ 0).card

/-- A column combination of `U` has weight at most the number of nonzero entries of `U`. -/
theorem wt_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n (ZMod 2)) (c : n → ZMod 2) : wt (U *ᵥ c) ≤ mwt U := by
  classical
  have hex : ∀ i ∈ supp (U *ᵥ c), ∃ j, U i j ≠ 0 := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    apply mem_supp.1 hi
    simp [Matrix.mulVec, dotProduct, hcon]
  have hsub : supp (U *ᵥ c) ⊆ (univ.filter fun p : m × n => U p.1 p.2 ≠ 0).image Prod.fst := by
    intro i hi
    obtain ⟨j, hj⟩ := hex i hi
    exact Finset.mem_image.2 ⟨(i, j), by simp [hj], rfl⟩
  unfold wt mwt
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

theorem mwt_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (ZMod 2)) :
    mwt Mᵀ = mwt M := by
  unfold mwt
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro a _ b _ hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    exact Prod.ext h2 h1
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨(b.2, b.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.2⟩, rfl⟩

/-- A row combination of `V` has weight at most the number of nonzero entries of `V`. -/
theorem wt_vecMul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (V : Matrix m n (ZMod 2)) (h : m → ZMod 2) : wt (h ᵥ* V) ≤ mwt V := by
  rw [← Matrix.mulVec_transpose, ← mwt_transpose V]
  exact wt_mulVec_le _ _

/-- **Distance bound for the product code.**  Let `dA` be a lower bound on the weight of
nonzero words of `ker A` and `dB` one for the left kernel of `B`.  Then every logical
`(U, V)` — zero syndrome, not of the form `(S B, A S)` — has weight at least
`min dA dB`. -/
theorem min_le_weight_of_logical (A : Matrix I' I (ZMod 2)) (B : Matrix J J' (ZMod 2))
    (U : Matrix I J' (ZMod 2)) (V : Matrix I' J (ZMod 2)) (dA dB : ℕ)
    (hdA : ∀ x : I → ZMod 2, x ≠ 0 → A *ᵥ x = 0 → dA ≤ wt x)
    (hdB : ∀ y : J → ZMod 2, y ≠ 0 → y ᵥ* B = 0 → dB ≤ wt y)
    (hcyc : A * U + V * B = 0)
    (hlog : ¬ ∃ S : Matrix I J (ZMod 2), U = S * B ∧ V = A * S) :
    min dA dB ≤ mwt U + mwt V := by
  have hAU : A * U = V * B := by
    have h := congrArg (fun M => M + V * B) hcyc
    simp only [zero_add, add_assoc] at h
    have h2 : V * B + V * B = 0 := by
      ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact zmod2_add_self _
    rw [h2, add_zero] at h
    exact h
  by_contra hlt
  push_neg at hlt
  apply hlog
  apply exists_stabilizer_of_projections_vanish A B U V hcyc
  · intro c hc
    by_contra hne
    have hker : A *ᵥ (U *ᵥ c) = 0 := by
      rw [Matrix.mulVec_mulVec, hAU, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero]
    have h1 := hdA _ hne hker
    have h2 := wt_mulVec_le U c
    have h3 := min_le_left dA dB
    omega
  · intro h hh
    by_contra hne
    have hker : (h ᵥ* V) ᵥ* B = 0 := by
      rw [Matrix.vecMul_vecMul, ← hAU, ← Matrix.vecMul_vecMul, hh, Matrix.zero_vecMul]
    have h1 := hdB _ hne hker
    have h2 := wt_vecMul_le V h
    have h3 := min_le_right dA dB
    omega

end HGP

end QEDVerify.Product
