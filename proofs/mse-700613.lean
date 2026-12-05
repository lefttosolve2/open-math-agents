import OMAStatements.S_mse_700613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_700613.main := by
  intro n
  rw [← Matrix.diagonal_one, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp [Real.exp_eq_exp_ℝ]
