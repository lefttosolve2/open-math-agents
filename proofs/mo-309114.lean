import OMAStatements.S_mo_309114

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_309114.main := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  have hA : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : Bᵀ = B := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hApsd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := fun v => by
    simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  have hBpsd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v) := fun v => by
    simp only [B, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hABpsd : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ ((A * B) *ᵥ v) := fun v => by
    simp only [A, B, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
  have hsymm := (h 2 A B hA hApsd hB hBpsd).mp hABpsd
  have h01 := congrFun (congrFun hsymm 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
