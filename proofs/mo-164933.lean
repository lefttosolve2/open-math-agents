import OMAStatements.S_mo_164933

open OMA.S_mo_164933 Matrix Finset
open scoped Matrix Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y hX hS
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G := Xᵀ * X
  have htr : (stackedDesign X)ᵀ = I₂ ⊗ₖ Xᵀ := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp [stackedDesign, I₂, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  have hW : (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [stackedCov, inv_kronecker]
  have hright : (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ = S⁻¹ ⊗ₖ Xᵀ := by
    rw [htr,hW,← mul_kronecker_mul]
    simp [I₂]
  have hprod : (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X = S⁻¹ ⊗ₖ G := by
    rw [hright, stackedDesign, ← mul_kronecker_mul, mul_one]
  have hcov : glsCov X S = S ⊗ₖ G⁻¹ := by
    unfold glsCov
    dsimp only
    rw [hprod, inv_kronecker, nonsing_inv_nonsing_inv _ hS]
  constructor
  · intro k j
    have he : ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ * stackedDesign X)⁻¹ *
        (stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹ = I₂ ⊗ₖ (G⁻¹ * Xᵀ) := by
      calc
        _ = glsCov X S * ((stackedDesign X)ᵀ * (stackedCov (n := n) S)⁻¹) :=
          Matrix.mul_assoc _ _ _
        _ = _ := by rw [hcov, hright, ← mul_kronecker_mul, mul_nonsing_inv _ hS]
    unfold glsEstimate olsEstimate
    rw [he]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, I₂,
      Matrix.one_apply]
    rw [sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [G]
  · intro k j₁ j₂
    rw [hcov]
    rfl
