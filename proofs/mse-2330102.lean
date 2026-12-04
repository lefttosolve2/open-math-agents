import OMAStatements.S_mse_2330102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2330102.main := by
  have hlow : Filter.Tendsto (fun x : ℝ => 1 - 1 / x) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [one_sub_div hx.ne', div_le_div_iff_of_pos_right hx]
    exact (Int.sub_one_lt_floor x).le
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [div_le_one hx]
    exact Int.floor_le x
