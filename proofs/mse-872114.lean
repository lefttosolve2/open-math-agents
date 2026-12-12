import OMAStatements.S_mse_872114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_872114.main := by
  have hs : Real.sin (105 / 180 * Real.pi) = (Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 4 := by
    rw [show 105 / 180 * Real.pi = Real.pi / 3 + Real.pi / 4 by ring, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hv : Real.sqrt (2 + Real.sqrt 3) = (Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2) / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    linear_combination (-(Real.sqrt 3 + 1) ^ 2 / 4) * h2 + (-1 / 2 : ℝ) * h3
  have hpos : 0 < Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2 := by positivity
  constructor
  · rw [hs, hv]
    ring
  · rw [hs, hv]
    intro h
    linarith
