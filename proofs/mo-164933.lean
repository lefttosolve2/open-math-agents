import OMAStatements.S_mo_164933
import Mathlib

open scoped Matrix Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hX hS
  have hT : (OMA.S_mo_164933.stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    unfold OMA.S_mo_164933.stackedDesign
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  have hW : (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
      S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold OMA.S_mo_164933.stackedCov; rw [Matrix.inv_kronecker]; simp
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have hM : (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
      OMA.S_mo_164933.stackedDesign X = S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hT, hW]; unfold OMA.S_mo_164933.stackedDesign
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; simp
  have hMinv : ((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
      OMA.S_mo_164933.stackedDesign X)⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    rw [hM, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv _ hS]
  constructor
  · intro k j
    unfold OMA.S_mo_164933.glsEstimate OMA.S_mo_164933.olsEstimate
    rw [hMinv, hT, hW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      hSS, Matrix.mul_one]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply]
  · intro k j₁ j₂
    unfold OMA.S_mo_164933.glsCov
    rw [hMinv, Matrix.kronecker_apply]
