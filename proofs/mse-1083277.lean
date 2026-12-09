import OMAStatements.S_mse_1083277
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1083277.main := by
  intro a b c h
  have key : ∀ t : ℝ, (2 : ℝ) ^ t + 2 * (t * Real.log 2) ≤ (8 : ℝ) ^ t := by
    intro t
    have e2 : (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring
    have e8 : (8 : ℝ) ^ t = Real.exp (t * Real.log 2) ^ 3 := by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul]
      congr 1
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [e2, e8]
    have hu0 : 0 < Real.exp (t * Real.log 2) := Real.exp_pos _
    have hl := Real.log_le_sub_one_of_pos hu0
    rw [Real.log_exp] at hl
    generalize Real.exp (t * Real.log 2) = u at hu0 hl ⊢
    nlinarith [mul_nonneg (sq_nonneg (u - 1)) (by linarith : (0 : ℝ) ≤ u + 2)]
  have ha := key a
  have hb := key b
  have hc := key c
  have hsum : a * Real.log 2 + b * Real.log 2 + c * Real.log 2 = 0 := by
    rw [← add_mul, ← add_mul, h, zero_mul]
  linarith
