import OMAStatements.S_mse_1933994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1933994.main := by
  intro x h
  have p := Real.sin_sq_add_cos_sq x
  have h2 : Real.cos (2 * x) = (Real.cos x - Real.sin x) * (Real.cos x + Real.sin x) := by
    rw [Real.cos_two_mul]
    linear_combination p
  have hm : (Real.cos x - Real.sin x) * (Real.cos x + Real.sin x) ≠ 0 := by rwa [← h2]
  have hcs : Real.cos x - Real.sin x ≠ 0 := left_ne_zero_of_mul hm
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, h2, ← add_div, div_eq_div_iff hm hcs]
  linear_combination (Real.sin x - Real.cos x) * p
