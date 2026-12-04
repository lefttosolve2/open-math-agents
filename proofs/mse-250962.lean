import OMAStatements.S_mse_250962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_250962.main := by
  intro x y
  rcases eq_or_ne (x ^ 4 + y ^ 4) 0 with h | h
  · rw [h, div_zero, abs_zero]
    positivity
  · have hpos : 0 < x ^ 4 + y ^ 4 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have e1 : |x ^ 2 * y ^ 3| = |x| ^ 2 * |y| ^ 3 := by rw [abs_mul, abs_pow, abs_pow]
    have e2 : x ^ 4 = |x| ^ 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    have e3 : y ^ 4 = |y| ^ 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [e1, e2, e3]
    have ha := abs_nonneg x
    have hb := abs_nonneg y
    nlinarith [mul_nonneg hb (sq_nonneg (|x| ^ 2 - |y| ^ 2)),
      mul_nonneg hb (mul_nonneg (sq_nonneg |x|) (sq_nonneg |y|)),
      mul_nonneg ha (add_nonneg (pow_nonneg ha 4) (pow_nonneg hb 4))]
