import OMAStatements.S_mse_1834521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1834521.main := by
  have hb : ∀ x y : ℝ, ‖x ^ 2 * y ^ 3 / (x ^ 4 + y ^ 4)‖ ≤ |y| / 2 := by
    intro x y
    rw [Real.norm_eq_abs, abs_div]
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ x ^ 4 + y ^ 4) with h | h
    · rw [← h, abs_zero, div_zero]
      positivity
    · rw [abs_of_pos h, div_le_iff₀ h]
      have e : |x ^ 2 * y ^ 3| = x ^ 2 * y ^ 2 * |y| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2), show y ^ 3 = y ^ 2 * y by ring,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y ^ 2)]
        ring
      rw [e]
      nlinarith [abs_nonneg y, mul_nonneg (abs_nonneg y) (sq_nonneg (x ^ 2 - y ^ 2))]
  refine squeeze_zero_norm (fun p => hb p.1 p.2) ?_
  have h := ((continuous_snd.abs).div_const (2 : ℝ)).tendsto ((0 : ℝ), (0 : ℝ))
  simpa using h
