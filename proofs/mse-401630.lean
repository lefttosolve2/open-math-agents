import OMAStatements.S_mse_401630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_401630.main := by
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1).log (by norm_num)
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have key : Filter.Tendsto (fun t : ℝ => t⁻¹ * Real.log (1 + 2 * t)) (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
    convert hd using 2
    · simp
    · simp
  have h2 := (Real.continuous_exp.tendsto 2).comp key
  refine h2.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hpos : 0 < 1 + 2 * t := by
    have := neg_abs_le t
    linarith
  show Real.exp (t⁻¹ * Real.log (1 + 2 * t)) = (1 + 2 * t) ^ (1 / t)
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring
