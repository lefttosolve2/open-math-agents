import OMAStatements.S_mse_3988781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3988781.main := by
  intro a b h
  have hid : (a + b + 2) * ((a - b) ^ 2 + (a - 2) ^ 2 + (b - 2) ^ 2) = -6 := by linear_combination 2 * h
  have hs : a + b + 2 < 0 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg hc (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (a - 2))) (sq_nonneg (b - 2)))]
  constructor
  · by_contra hc
    push_neg at hc
    have k1 : 0 ≤ (-(a + b + 2)) * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have k2 : 0 ≤ (-(a + b + 7 / 3)) * ((a + b) ^ 2 - 25 / 3 * (a + b) + 175 / 9) := mul_nonneg (by linarith) (by nlinarith [sq_nonneg (a + b)])
    nlinarith [k1, k2, h]
  · linarith
