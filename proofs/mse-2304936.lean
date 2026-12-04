import OMAStatements.S_mse_2304936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2304936.main := by
  intro a b c h
  have hz : c ^ 3 = -a ^ 3 - b ^ 3 := by linarith
  have e1 : b ^ 3 * c ^ 3 = b ^ 3 * (-a ^ 3 - b ^ 3) := by rw [hz]
  have e2 : a ^ 3 * c ^ 3 = a ^ 3 * (-a ^ 3 - b ^ 3) := by rw [hz]
  nlinarith [e1, e2, sq_nonneg (3 * a ^ 3 + 2 * b ^ 3), sq_nonneg (b ^ 3)]
