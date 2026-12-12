import OMAStatements.S_mse_3117979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3117979.main := by
  have e1 : Real.pi / 9 = 2 * (Real.pi / 18) := by ring
  have e3 : Real.sin (3 * (Real.pi / 18)) = 1 / 2 := by
    rw [show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  rw [Real.sin_three_mul] at e3
  rw [e1, Real.cos_two_mul, Real.cos_sq']
  linear_combination (-(Real.sin (Real.pi / 18) + 1 / 2)) * e3
