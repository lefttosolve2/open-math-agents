import OMAStatements.S_mse_3512104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3512104.main := by
  intro x y _
  have aux : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 6 * (u ^ 3 * v ^ 3) ≤ (u ^ 2 + v ^ 2) * (9 * u ^ 4 + v ^ 4) := by
    intro u v hu hv
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg u) (sq_nonneg v)) (sq_nonneg (3 * u ^ 2 - v ^ 2)),
      mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg v)) (sq_nonneg (u - v)), pow_nonneg (mul_nonneg hu hv) 3]
  have e : (|x| ^ 2 + |y| ^ 2) * (9 * |x| ^ 4 + |y| ^ 4) = (x ^ 2 + y ^ 2) * (9 * x ^ 4 + y ^ 4) := by
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs, sq_abs]
    ring
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ 9 * x ^ 4 + y ^ 4) with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    positivity
  · rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by norm_num), abs_mul, abs_pow, abs_pow]
    have := aux |x| |y| (abs_nonneg x) (abs_nonneg y)
    rw [e] at this
    linarith
