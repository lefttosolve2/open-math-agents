import OMAStatements.S_mse_2096027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2096027.main := by
  have hg : Filter.Tendsto (fun x : ℝ => (x + 3) ^ (-(1 / 6 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp (Filter.tendsto_atTop_add_const_right _ 3 Filter.tendsto_id)
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    have h3 : (0 : ℝ) < x + 3 := by linarith
    calc (x + 2) ^ (1 / 3 : ℝ) / Real.sqrt (x + 3) ≤ (x + 3) ^ (1 / 3 : ℝ) / Real.sqrt (x + 3) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (Real.sqrt_nonneg _)
      _ = (x + 3) ^ (-(1 / 6 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub h3]
          congr 1
          norm_num
