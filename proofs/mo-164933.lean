import OMAStatements.S_mo_164933
import Mathlib

/-!
Everything is a Kronecker product. The weight matrix is `S⁻¹ ⊗ 1`, the stacked design is `1 ⊗ X`,
so `X*ᵀ W X* = S⁻¹ ⊗ (Xᵀ X)` with inverse `S ⊗ (Xᵀ X)⁻¹`. This gives the covariance entries, and
`(X*ᵀ W X*)⁻¹ X*ᵀ W = 1 ⊗ ((Xᵀ X)⁻¹ Xᵀ)`, which acts on each response separately as the ordinary
least squares estimator.
-/

open scoped Matrix Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y _ hS
  have hW : (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
      S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold OMA.S_mo_164933.stackedCov
    rw [Matrix.inv_kronecker, inv_one]
  have hT : (OMA.S_mo_164933.stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
    unfold OMA.S_mo_164933.stackedDesign
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hA : (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
      S⁻¹ ⊗ₖ Xᵀ := by
    rw [hT, hW, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hB : (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
      OMA.S_mo_164933.stackedDesign X = S⁻¹ ⊗ₖ (Xᵀ * X) := by
    rw [hA]
    unfold OMA.S_mo_164933.stackedDesign
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hC : (S⁻¹ ⊗ₖ (Xᵀ * X))⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    rw [Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv S hS]
  constructor
  · intro k j
    have hE : (S ⊗ₖ (Xᵀ * X)⁻¹) * (OMA.S_mo_164933.stackedDesign X)ᵀ *
        (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
      rw [Matrix.mul_assoc, hA, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv S hS]
    show (((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
        OMA.S_mo_164933.stackedDesign X)⁻¹ * (OMA.S_mo_164933.stackedDesign X)ᵀ *
        (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹).mulVec y (k, j) =
      ((Xᵀ * X)⁻¹ * Xᵀ).mulVec (fun i => y (k, i)) j
    rw [hB, hC, hE]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · intro k j₁ j₂
    show (((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
        OMA.S_mo_164933.stackedDesign X)⁻¹) (k, j₁) (k, j₂) = S k k * (Xᵀ * X)⁻¹ j₁ j₂
    rw [hB, hC]
    rfl
