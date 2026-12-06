import OMAStatements.S_mse_1792391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1792391.main := by
  intro a b _ hab
  have h := tendsto_rpow_neg_atTop (show 0 < b - a by linarith)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [← Real.rpow_sub hx, neg_sub]
