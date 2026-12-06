import OMAStatements.S_mse_1507437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1507437.main := by
  intro A B C h
  have hC : Real.sin (C / 2) = Real.cos (A / 2 + B / 2) := by
    rw [show C / 2 = Real.pi / 2 - (A / 2 + B / 2) by linarith, Real.sin_pi_div_two_sub]
  rw [hC, Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq (A / 2)
  have h2 := Real.sin_sq_add_cos_sq (B / 2)
  linear_combination Real.cos (B / 2) ^ 2 * h1 + (1 - Real.sin (A / 2) ^ 2) * h2
