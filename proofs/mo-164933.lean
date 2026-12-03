import OMAStatements.S_mo_164933
import Mathlib

open scoped Matrix Kronecker

/-- The Gram matrix of the stacked model is `S⁻¹ ⊗ (Xᵀ X)`. -/
theorem OMA.aux_gram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X) = S⁻¹ ⊗ₖ (Xᵀ * X) := by
  rw [Matrix.inv_kronecker, inv_one, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, Matrix.mul_one]

/-- The inverse of the Gram matrix is `S ⊗ (Xᵀ X)⁻¹`. -/
theorem OMA.aux_inv {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : IsUnit S.det) :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X))⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := by
  rw [OMA.aux_gram, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv S hS]

/-- The GLS hat matrix is `1 ⊗ ((Xᵀ X)⁻¹ Xᵀ)`. -/
theorem OMA.aux_hat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : IsUnit S.det) :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X))⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ *
        (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
  rw [OMA.aux_inv X S hS, Matrix.inv_kronecker, inv_one, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
    Matrix.mul_one, Matrix.mul_nonsing_inv S hS]

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hM hS
  constructor
  · intro k j
    show (((((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X))⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ *
        (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).mulVec y) (k, j) =
      ((Xᵀ * X)⁻¹ * Xᵀ).mulVec (fun i => y (k, i)) j
    rw [OMA.aux_hat X S hS]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro k j₁ j₂
    show (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X))⁻¹ (k, j₁) (k, j₂) = S k k * (Xᵀ * X)⁻¹ j₁ j₂
    rw [OMA.aux_inv X S hS]
    rfl
