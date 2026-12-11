import OMAStatements.S_mse_2043013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2043013.main := by
  intro x
  have p := Real.sin_sq_add_cos_sq x
  have key : x ^ 2 * Real.sin x + x * Real.cos x + x ^ 2 + 1 / 2 = ((x * Real.cos x + 1) ^ 2 + (x * (1 + Real.sin x)) ^ 2) / 2 := by
    linear_combination (-x ^ 2 / 2) * p
  rw [key]
  by_contra hneg
  push_neg at hneg
  have h1 : (x * Real.cos x + 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x * Real.cos x + 1), sq_nonneg (x * (1 + Real.sin x))]
  have h2 : (x * (1 + Real.sin x)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x * Real.cos x + 1), sq_nonneg (x * (1 + Real.sin x))]
  have e1 : x * Real.cos x + 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
  have e2 : x * (1 + Real.sin x) = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
  have e3 : (x * Real.cos x) ^ 2 = x * (1 + Real.sin x) * (x * (1 - Real.sin x)) := by
    linear_combination x ^ 2 * p
  rw [e2, show x * Real.cos x = -1 by linarith] at e3
  norm_num at e3
