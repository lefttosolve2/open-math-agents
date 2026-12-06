import OMAStatements.S_mo_422965
import Mathlib

/-!
# Rayleigh bounds for a positive definite matrix

Spectral theorem: `B = U D Uᵀ` with `U` orthogonal and `D` the diagonal matrix of eigenvalues
`μ`. With `y = Uᵀ z` this gives `z ⬝ z = ∑ y_i^2` and `z ⬝ B z = ∑ μ_i y_i^2`, hence
`μ_min (z ⬝ z) ≤ z ⬝ B z ≤ μ_max (z ⬝ z)`. Take square roots (the eigenvalues are nonnegative).
-/

theorem OMA.solution : type_of% @OMA.S_mo_422965.main := by
  intro n B hB imin imax hmin hmax z
  set U : Matrix (Fin n) (Fin n) ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have h1 : U * U.transpose = 1 := by
    have h := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hspec0 := hB.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
    ← hU] at hspec0
  set μ : Fin n → ℝ := hB.isHermitian.eigenvalues with hμ
  have hnn : ∀ i, 0 ≤ μ i := fun i => hB.posSemidef.eigenvalues_nonneg i
  set y : Fin n → ℝ := U.transpose.mulVec z with hy
  have hzz : z ⬝ᵥ z = ∑ i, y i ^ 2 := by
    have h2 : y ⬝ᵥ y = z ⬝ᵥ z := by
      rw [hy, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h1,
        Matrix.one_mulVec]
    rw [← h2]
    simp [dotProduct, pow_two]
  have hzBz : z ⬝ᵥ B.mulVec z = ∑ i, μ i * y i ^ 2 := by
    rw [hspec0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← hy]
    simp only [dotProduct, Matrix.mulVec_diagonal, pow_two]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · rw [← Real.sqrt_mul (hnn imin), hzz, hzBz, Finset.mul_sum]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _))
  · rw [← Real.sqrt_mul (hnn imax), hzz, hzBz, Finset.mul_sum]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _))
