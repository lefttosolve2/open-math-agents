import OMAStatements.S_mse_856237
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_856237.main := by
  intro x
  rw [Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq x
  have hid : 2 - 2 * Real.sin x * Real.cos x - Real.sin x ^ 4 =
      (Real.sin x - Real.cos x) ^ 2 + Real.cos x ^ 2 + Real.cos x ^ 2 * Real.sin x ^ 2 := by
    linear_combination (-(Real.sin x ^ 2 + 2)) * hsc
  have key : 2 * Real.sin x * Real.cos x + Real.sin x ^ 4 < 2 := by
    nlinarith [hid, sq_nonneg (2 * Real.sin x - 3 * Real.cos x), sq_nonneg (Real.cos x),
      mul_nonneg (sq_nonneg (Real.cos x)) (sq_nonneg (Real.sin x)), hsc]
  have hx : x * Real.sin x ^ 2 ≤ x ^ 2 / 4 + Real.sin x ^ 4 := by
    nlinarith [sq_nonneg (x / 2 - Real.sin x ^ 2)]
  linarith
