import OMAStatements.S_mse_4838115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4838115.main := by
  intro x y _ _ _ _ h
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := Real.sqrt_nonneg 3
  have hsq : 3 ≤ (Real.sin x + Real.sin y) ^ 2 := by nlinarith [mul_self_le_mul_self hs h]
  by_contra hc
  push_neg at hc
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y, sq_nonneg (Real.sin x - Real.sin y), sq_nonneg (Real.cos x - Real.cos y)]
