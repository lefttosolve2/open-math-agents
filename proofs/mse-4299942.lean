import OMAStatements.S_mse_4299942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4299942.main := by
  have h1 : Real.cos (3 * Real.pi / 10 + Real.pi / 10) = Real.cos (3 * Real.pi / 10) * Real.cos (Real.pi / 10) - Real.sin (3 * Real.pi / 10) * Real.sin (Real.pi / 10) := Real.cos_add _ _
  have h2 : Real.cos (3 * Real.pi / 10 - Real.pi / 10) = Real.cos (3 * Real.pi / 10) * Real.cos (Real.pi / 10) + Real.sin (3 * Real.pi / 10) * Real.sin (Real.pi / 10) := Real.cos_sub _ _
  have e1 : 3 * Real.pi / 10 + Real.pi / 10 = 2 * (Real.pi / 5) := by ring
  have e2 : 3 * Real.pi / 10 - Real.pi / 10 = Real.pi / 5 := by ring
  rw [e1, Real.cos_two_mul, Real.cos_pi_div_five] at h1
  rw [e2, Real.cos_pi_div_five] at h2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-1 / 2) * h1 + (-1 / 2) * h2 + (1 / 16) * h5
