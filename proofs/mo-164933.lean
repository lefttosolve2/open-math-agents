import OMAStatements.S_mo_164933
import Mathlib

/-!
# Proof of MathOverflow 164933: Zellner's identity for seemingly unrelated regressions

For two-equation GLS with identical design matrix `X` (`X* = I_2 ⊗ X`) and block covariance
`Σ_ε = S ⊗ I_n`, we apply Kronecker product transpose, multiplication, and inverse identities
to show `(X*ᵀ Σ_ε⁻¹ X*)⁻¹ = S ⊗ (Xᵀ X)⁻¹` and `(X*ᵀ Σ_ε⁻¹ X*)⁻¹ X*ᵀ Σ_ε⁻¹ = I_2 ⊗ ((Xᵀ X)⁻¹ Xᵀ)`.
This immediately yields both equality of parameter estimates and equality of diagonal covariance blocks.
-/

namespace OMA.P_mo_164933

open OMA.S_mo_164933
open scoped Matrix Kronecker

private lemma kronecker_transpose {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

private lemma kronecker_mul {m₁ k₁ n₁ m₂ k₂ n₂ : Type*}
    [Fintype k₁] [Fintype k₂]
    (A₁ : Matrix m₁ k₁ ℝ) (A₂ : Matrix k₁ n₁ ℝ)
    (B₁ : Matrix m₂ k₂ ℝ) (B₂ : Matrix k₂ n₂ ℝ) :
    (A₁ ⊗ₖ B₁) * (A₂ ⊗ₖ B₂) = (A₁ * A₂) ⊗ₖ (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  ring

private lemma kronecker_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    ((1 : Matrix m m ℝ) ⊗ₖ (1 : Matrix n n ℝ)) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h₁, h₂]

private lemma inv_stackedCov {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsUnit S.det) :
    (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [stackedCov, kronecker_mul, Matrix.mul_nonsing_inv S hS, mul_one, kronecker_one]

private lemma glsCov_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hXX : IsUnit (Xᵀ * X).det) (hS : IsUnit S.det) :
    glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := by
  dsimp only [glsCov]
  rw [stackedDesign, kronecker_transpose, inv_stackedCov (n := n) S hS,
    kronecker_mul, kronecker_mul]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  apply Matrix.inv_eq_right_inv
  rw [kronecker_mul, Matrix.nonsing_inv_mul S hS, Matrix.mul_nonsing_inv (Xᵀ * X) hXX,
    kronecker_one]

theorem proof_main :
    ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 2 × Fin n → ℝ),
      IsUnit (Xᵀ * X).det →
      IsUnit S.det →
      (∀ (k : Fin 2) (j : Fin p),
        glsEstimate X S y (k, j) = olsEstimate X (fun i => y (k, i)) j) ∧
      (∀ (k : Fin 2) (j₁ j₂ : Fin p),
        glsCov X S (k, j₁) (k, j₂) = S k k * (Xᵀ * X)⁻¹ j₁ j₂) := by
  intro n p X S y hXX hS
  have hcov : glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := glsCov_eq X S hXX hS
  refine ⟨?_, ?_⟩
  · intro k j
    dsimp only [glsEstimate, olsEstimate]
    have hmat :
        ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ *
          (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
      have h1 :
          ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ =
            S ⊗ₖ (Xᵀ * X)⁻¹ := hcov
      rw [h1, stackedDesign, kronecker_transpose, inv_stackedCov (n := n) S hS,
        kronecker_mul, kronecker_mul]
      simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_nonsing_inv S hS]
    rw [hmat]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  · intro k j₁ j₂
    rw [hcov]
    rfl

end OMA.P_mo_164933

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := @OMA.P_mo_164933.proof_main
