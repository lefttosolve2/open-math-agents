import OMAStatements.S_mse_4661379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4661379.main := by
  intro a b ha hb
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ a ^ 2 - 1 by nlinarith)
  have ht := Real.sq_sqrt (show (0 : ℝ) ≤ b ^ 2 - 1 by nlinarith)
  have s0 := Real.sqrt_nonneg (a ^ 2 - 1)
  have t0 := Real.sqrt_nonneg (b ^ 2 - 1)
  have hX : (Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1)) ^ 2 = (a ^ 2 - 1) * (b ^ 2 - 1) := by
    rw [mul_pow, hs, ht]
  have hY : 0 ≤ a * b - 1 := by nlinarith
  have hX0 := mul_nonneg s0 t0
  nlinarith [hX, sq_nonneg (a - b), hX0, hY]
