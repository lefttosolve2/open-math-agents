import OMAStatements.S_mse_2199970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2199970.main := by
  intro x y
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg x) (by positivity : (0 : ℝ) ≤ y ^ 4)) with h | h
  · rw [← h, div_zero, abs_zero]
    norm_num
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_mul, abs_of_nonneg (sq_nonneg y)]
    nlinarith [sq_nonneg (|x| - y ^ 2), sq_abs x]
