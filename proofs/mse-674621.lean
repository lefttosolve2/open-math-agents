import OMAStatements.S_mse_674621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_674621.main := by
  intro z
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  generalize (Real.sqrt 3 : ℂ) = s at hs ⊢
  have hq : (z - (s / 2 + Complex.I / 2)) * (z - (-s / 2 + Complex.I / 2)) =
      z ^ 2 - Complex.I * z - 1 := by
    linear_combination (1 / 4 : ℂ) * Complex.I_sq - (1 / 4 : ℂ) * hs
  have hf : z ^ 3 - Complex.I =
      (z + Complex.I) * ((z - (s / 2 + Complex.I / 2)) * (z - (-s / 2 + Complex.I / 2))) := by
    rw [hq]
    linear_combination z * Complex.I_sq
  rw [← sub_eq_zero, hf]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
