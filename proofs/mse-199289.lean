import OMAStatements.S_mse_199289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_199289.main := by
  intro n
  rw [show (3 : ℕ) = 2 + 1 by norm_num, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]
