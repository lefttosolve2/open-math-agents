import OMAStatements.S_mse_2541202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2541202.main := by
  constructor
  · have h1 := Real.sin_le (Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 8))
    rw [Real.sin_arctan] at h1
    have h65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt (1 + (1 / 8 : ℝ) ^ 2) = Real.sqrt 65 / 8 := by
      rw [show (1 : ℝ) + (1 / 8) ^ 2 = (Real.sqrt 65 / 8) ^ 2 by rw [div_pow (Real.sqrt 65) 8 2, h65]; norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [h2] at h1
    calc 1 / Real.sqrt 65 = 1 / 8 / (Real.sqrt 65 / 8) := by rw [div_div_eq_mul_div]; ring
      _ ≤ Real.arctan (1 / 8) := h1
  · have h := Real.le_tan (Real.arctan_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 8)) (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at h
