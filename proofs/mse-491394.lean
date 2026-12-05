import OMAStatements.S_mse_491394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_491394.main := by
  constructor
  · intro a b ha hb hab
    have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have s0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : a + 16 ≤ Real.sqrt 5 * Real.sqrt (a ^ 2 + 64) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a - 4)]))
    have h2 : 2 * b + 1 ≤ Real.sqrt 5 * Real.sqrt (b ^ 2 + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg (b - 2)]))
    have h3 : 8 ≤ a + 2 * b := by nlinarith [sq_nonneg (a - 2 * b)]
    nlinarith
  · refine ⟨4, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [show (4 : ℝ) ^ 2 + 64 = 4 ^ 2 * 5 by norm_num, show (2 : ℝ) ^ 2 + 1 = 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
