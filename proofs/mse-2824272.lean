import OMAStatements.S_mse_2824272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2824272.main := by
  rintro ⟨x₀, y₀, h⟩
  have hden : 0 < 1 + x₀ ^ 4 + y₀ ^ 2 := by positivity
  have hm1 : -1 / 2 < x₀ ^ 2 * y₀ / (1 + x₀ ^ 4 + y₀ ^ 2) := by
    rw [lt_div_iff₀ hden]
    nlinarith [sq_nonneg (x₀ ^ 2 + y₀)]
  set m := x₀ ^ 2 * y₀ / (1 + x₀ ^ 4 + y₀ ^ 2) with hm
  have hc : 0 < 2 * m + 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (|m| / (2 * m + 1))
  have hN' : |m| < N * (2 * m + 1) := (div_lt_iff₀ hc).mp hN
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hs1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hs4 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 4 := by
    have := pow_le_pow_right₀ hs1 (show 1 ≤ 4 by norm_num)
    rwa [pow_one] at this
  have hkey : |m| < (2 * m + 1) * ((N : ℝ) + 1) := by nlinarith
  have h2 := h ((N : ℝ) + 1) (-(((N : ℝ) + 1) ^ 2))
  have hden2 : 0 < 1 + ((N : ℝ) + 1) ^ 4 + (-(((N : ℝ) + 1) ^ 2)) ^ 2 := by positivity
  rw [le_div_iff₀ hden2] at h2
  nlinarith [neg_abs_le m, mul_le_mul_of_nonneg_left hs4 hc.le]
