import OMAStatements.S_mse_948726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_948726.main := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h
  · positivity
  · show (n : ℝ) / ((n : ℝ) ^ 2 + 1) ≤ 2 * (1 / ((n : ℝ) + 1))
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
