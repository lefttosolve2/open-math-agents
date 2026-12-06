import OMAStatements.S_mse_1337951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1337951.main := by
  intro h
  have h1 := h (Real.pi / 4)
  rw [Real.tan_pi_div_four, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four] at h1
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 / 2 / (Real.sqrt 2 / 2) = 1 := div_self (by positivity)
  rw [h2, div_one, show (1 : ℝ) + 1 = 2 by norm_num, eq_div_iff (by positivity)] at h1
  nlinarith
