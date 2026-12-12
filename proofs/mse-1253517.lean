import OMAStatements.S_mse_1253517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1253517.main := by
  intro A B hA hB
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [mul_pos hA hB, sq_nonneg (A - B)]
