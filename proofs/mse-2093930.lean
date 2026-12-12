import OMAStatements.S_mse_2093930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2093930.main := by
  intro x y
  have hs2 : Real.sqrt (y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have ht2 : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  by_contra hc
  push_neg at hc
  have h1 : (x - Real.sqrt (y ^ 2 + 1)) ^ 2 + (y - Real.sqrt (x ^ 2 + 1)) ^ 2 ≤ 0 := by nlinarith
  have hx2 : (x - Real.sqrt (y ^ 2 + 1)) ^ 2 = 0 := by nlinarith [sq_nonneg (x - Real.sqrt (y ^ 2 + 1)), sq_nonneg (y - Real.sqrt (x ^ 2 + 1))]
  have hy2 : (y - Real.sqrt (x ^ 2 + 1)) ^ 2 = 0 := by nlinarith [sq_nonneg (x - Real.sqrt (y ^ 2 + 1)), sq_nonneg (y - Real.sqrt (x ^ 2 + 1))]
  have hx : x = Real.sqrt (y ^ 2 + 1) := by linarith [pow_eq_zero_iff (two_ne_zero) |>.mp hx2]
  have hy : y = Real.sqrt (x ^ 2 + 1) := by linarith [pow_eq_zero_iff (two_ne_zero) |>.mp hy2]
  rw [← hx] at hs2
  rw [← hy] at ht2
  linarith
