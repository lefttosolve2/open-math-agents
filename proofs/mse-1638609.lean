import OMAStatements.S_mse_1638609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1638609.main := by
  intro a h
  have e : (a ^ 2 + 2 * a - 14) ^ 3 - 21 * (a ^ 2 + 2 * a - 14) + 35
      = (a ^ 3 + 6 * a ^ 2 - 9 * a - 69) * (a ^ 3 - 21 * a + 35) := by ring
  rw [e, h, mul_zero]
