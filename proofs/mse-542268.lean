import OMAStatements.S_mse_542268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_542268.main := by
  apply squeeze_zero_norm (a := fun p : ℝ × ℝ => |p.1|)
  · intro p
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)) with h | h
    · rw [← h, div_zero]
      exact abs_nonneg _
    · rw [div_le_iff₀ h]
      have h2 : |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · have hc : Continuous (fun p : ℝ × ℝ => |p.1|) := by fun_prop
    simpa using hc.tendsto (0, 0)
