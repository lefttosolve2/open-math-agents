import OMAStatements.S_mse_1963056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1963056.main := by
  have h50 : 50 * Real.pi / 180 = Real.pi / 2 - 40 * Real.pi / 180 := by ring
  have h10 : 10 * Real.pi / 180 = Real.pi / 2 - 2 * (40 * Real.pi / 180) := by ring
  rw [h50, h10, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, Real.sin_two_mul]
  ring
