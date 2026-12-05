import OMAStatements.S_mse_154505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_154505.main := by
  intro A B C h
  have hC : C = Real.pi - (A + B) := by linarith
  subst hC
  have e1 : Real.sin (2 * (Real.pi - (A + B))) = -(2 * Real.sin (A + B) * Real.cos (A + B)) := by
    rw [show 2 * (Real.pi - (A + B)) = 2 * Real.pi - 2 * (A + B) by ring, Real.sin_two_pi_sub,
      Real.sin_two_mul]
  rw [e1, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination (-2 * Real.sin A * Real.cos A) * Real.sin_sq_add_cos_sq B +
    (-2 * Real.sin B * Real.cos B) * Real.sin_sq_add_cos_sq A
