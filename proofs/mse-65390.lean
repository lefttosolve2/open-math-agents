import OMAStatements.S_mse_65390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_65390.main := by
  intro a b hb0 hb1
  rcases hb0.eq_or_lt with rfl | hb
  · apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [Real.zero_rpow hx.ne', mul_zero]
  · have hl : 0 < -Real.log b := by
      have := Real.log_neg hb hb1
      linarith
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (-Real.log b) hl
    apply h.congr'
    filter_upwards with x
    rw [Real.rpow_def_of_pos hb]
    ring_nf
