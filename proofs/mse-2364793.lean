import OMAStatements.S_mse_2364793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2364793.main := by
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination ((-3 * Complex.I ^ 2 + (Real.sqrt 3 : ℂ) * Complex.I ^ 3) / 8) * h + ((-9 + 3 * (Real.sqrt 3 : ℂ) * Complex.I) / 8) * Complex.I_sq
