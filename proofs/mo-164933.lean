import OMAStatements.S_mo_164933
import Mathlib

-- Credit: @Oceanswave
/-! We prove Zellner's theorem for two-equation seemingly unrelated regressions with identical
design matrix `X` using Kronecker product identities. Since `(S ⊗ I_n)⁻¹ = S⁻¹ ⊗ I_n` and
`(I_2 ⊗ X)ᵀ = I_2 ⊗ Xᵀ`, the normal matrix satisfies
`X*ᵀ Σ_ε⁻¹ X* = S⁻¹ ⊗ (Xᵀ X)`, whose inverse is `S ⊗ (Xᵀ X)⁻¹`. This immediately gives the
within-equation covariance blocks `S k k * (Xᵀ X)⁻¹` and reduces the GLS estimator matrix
`(X*ᵀ Σ_ε⁻¹ X*)⁻¹ X*ᵀ Σ_ε⁻¹` to `I_2 ⊗ ((Xᵀ X)⁻¹ Xᵀ)`, matching equation-by-equation OLS. -/

namespace OMA.RefutB44_mo_164933

open scoped Matrix Kronecker

private lemma stackedCov_inv {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsUnit S.det) :
    (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
      S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [OMA.S_mo_164933.stackedCov, ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv S hS,
    mul_one, Matrix.one_kronecker_one]

private lemma stackedDesign_transpose {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (OMA.S_mo_164933.stackedDesign X)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Xᵀ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [OMA.S_mo_164933.stackedDesign, Matrix.transpose_apply, Matrix.kronecker_apply,
    Matrix.one_apply]
  by_cases h : j₁ = i₁
  · subst h; simp
  · have h' : i₁ ≠ j₁ := Ne.symm h
    simp [h, h']

private lemma normalMatrix_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : IsUnit S.det) :
    (OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
      OMA.S_mo_164933.stackedDesign X = S⁻¹ ⊗ₖ (Xᵀ * X) := by
  rw [stackedDesign_transpose, stackedCov_inv S hS, OMA.S_mo_164933.stackedDesign,
    ← Matrix.mul_kronecker_mul, one_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma glsCov_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hX : IsUnit (Xᵀ * X).det) (hS : IsUnit S.det) :
    OMA.S_mo_164933.glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := by
  unfold OMA.S_mo_164933.glsCov
  dsimp only
  rw [normalMatrix_eq X S hS]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul S hS,
    Matrix.mul_nonsing_inv (Xᵀ * X) hX, Matrix.one_kronecker_one]

private lemma glsMatrix_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hX : IsUnit (Xᵀ * X).det) (hS : IsUnit S.det) :
    ((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
        OMA.S_mo_164933.stackedDesign X)⁻¹ *
      (OMA.S_mo_164933.stackedDesign X)ᵀ *
      (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
  have hcov : ((OMA.S_mo_164933.stackedDesign X)ᵀ * (OMA.S_mo_164933.stackedCov (n := n) S)⁻¹ *
      OMA.S_mo_164933.stackedDesign X)⁻¹ = S ⊗ₖ (Xᵀ * X)⁻¹ := glsCov_eq X S hX hS
  rw [hcov, stackedDesign_transpose, stackedCov_inv S hS,
    ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv S hS, Matrix.mul_one]

private lemma one_kronecker_mulVec {n p : ℕ} (M : Matrix (Fin p) (Fin n) ℝ)
    (y : Fin 2 × Fin n → ℝ) (k : Fin 2) (j : Fin p) :
    (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M).mulVec y) (k, j) =
      (M.mulVec (fun i => y (k, i))) j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ k' : Fin 2,
      (∑ i : Fin n, ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ M) (k, j) (k', i) * y (k', i)) =
        if k = k' then ∑ i : Fin n, M j i * y (k', i) else 0 := by
    intro k'
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne hk, zero_mul, zero_mul]
  simp_rw [hsum]
  rw [Finset.sum_ite_eq Finset.univ k]
  simp only [Finset.mem_univ, if_true]

private lemma zellner_sur
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y : Fin 2 × Fin n → ℝ)
    (hX : IsUnit (Xᵀ * X).det) (hS : IsUnit S.det) :
    (∀ (k : Fin 2) (j : Fin p),
      OMA.S_mo_164933.glsEstimate X S y (k, j) =
        OMA.S_mo_164933.olsEstimate X (fun i => y (k, i)) j) ∧
    (∀ (k : Fin 2) (j₁ j₂ : Fin p),
      OMA.S_mo_164933.glsCov X S (k, j₁) (k, j₂) = S k k * (Xᵀ * X)⁻¹ j₁ j₂) := by
  constructor
  · intro k j
    unfold OMA.S_mo_164933.glsEstimate OMA.S_mo_164933.olsEstimate
    rw [glsMatrix_eq X S hX hS, one_kronecker_mulVec]
  · intro k j₁ j₂
    rw [glsCov_eq X S hX hS, Matrix.kronecker_apply]

end OMA.RefutB44_mo_164933

theorem OMA.solution : type_of% @OMA.S_mo_164933.main :=
  OMA.RefutB44_mo_164933.zellner_sur
