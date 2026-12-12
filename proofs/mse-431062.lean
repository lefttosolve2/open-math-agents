import OMAStatements.S_mse_431062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_431062.main := by
  have ha : Filter.Tendsto (fun x : ℝ => |x|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ => |x|) (nhds 0) (nhds |(0 : ℝ)|) := (continuous_abs.tendsto 0)
    rw [abs_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ ha
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
