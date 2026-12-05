import OMAStatements.S_mse_1868804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1868804.main := by
  refine squeeze_zero_norm (a := fun x : ℝ => |x|) (fun x => ?_) ?_
  · calc ‖x * Real.sin (1 / x)‖ = |x| * |Real.sin (1 / x)| := by simp [norm_mul]
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |x| := mul_one _
  · have h : Filter.Tendsto (fun x : ℝ => |x|) (nhds 0) (nhds |0|) := continuous_abs.tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
