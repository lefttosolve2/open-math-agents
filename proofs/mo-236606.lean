import OMAStatements.S_mo_236606

open OMA.S_mo_236606

namespace OMA.P_mo_236606

open Matrix in
theorem hdet' {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (c : ℝ) (X : Matrix n n ℝ)
    (W : Matrix n (Fin r) ℝ) :
    det (1 - c • (X * W * Wᵀ)) = det (1 - c • (Wᵀ * X * W)) := by
  have h1 := det_one_sub_mul_comm (c • (X * W)) Wᵀ
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc] at h1
  exact h1

end OMA.P_mo_236606

open Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQ1 hQ2 ha hd hl
  intro A D U W l
  rw [Matrix.eval_charpoly]
  have hU : U * Uᵀ = fromBlocks 0 0 0 1 := by
    simp only [U]; rw [transpose_fromRows, fromRows_mul_fromCols]; simp
  have hD : D = d₁ • (1 : Matrix (Index m r) (Index m r) ℝ) + (d₂ - d₁) • (U * Uᵀ) := by
    rw [hU, ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
    simp only [D]
    congr 1 <;> simp [sub_smul]
  have hL : diagonal l * diagonal (fun i => (l i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hl i)
  have hdl : diagonal l = (t - d₁) • (1 : Matrix (Index m r) (Index m r) ℝ) - diagonal a := by
    ext i j
    by_cases h : i = j
    · subst h; simp [l]
    · simp [h]
  have e1 : Q * diagonal l * Qᵀ = (t - d₁) • (1 : Matrix (Index m r) (Index m r) ℝ) - A := by
    rw [hdl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2]
  have e2 : Q * diagonal l * (diagonal (fun i => (l i)⁻¹) * W * Wᵀ) * Qᵀ = U * Uᵀ := by
    calc Q * diagonal l * (diagonal (fun i => (l i)⁻¹) * W * Wᵀ) * Qᵀ
        = Q * ((diagonal l * diagonal (fun i => (l i)⁻¹)) * (Qᵀ * (U * (Uᵀ * (Q * Qᵀ))))) := by
          simp only [W, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = U * Uᵀ := by
          rw [hL, hQ2, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc Q, hQ2,
            Matrix.one_mul]
  have hsc : scalar (Index m r) t = t • (1 : Matrix (Index m r) (Index m r) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal]; rfl
  have key : scalar (Index m r) t - (A + D) = Q * diagonal l *
      (1 - (d₂ - d₁) • (diagonal (fun i => (l i)⁻¹) * W * Wᵀ)) * Qᵀ := by
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e1, Matrix.mul_smul, Matrix.smul_mul,
      e2, hsc]
    module
  have hdet := OMA.P_mo_236606.hdet' (d₂ - d₁) (diagonal (fun i => (l i)⁻¹)) W
  have hQd : det Q * det Qᵀ = 1 := by rw [← det_mul, hQ2, det_one]
  have hfin : ∀ p q : ℝ, det Q * p * q * det Qᵀ = p * q := fun p q => by
    linear_combination p * q * hQd
  rw [key, det_mul, det_mul, det_mul, det_diagonal, hdet]
  exact hfin _ _
