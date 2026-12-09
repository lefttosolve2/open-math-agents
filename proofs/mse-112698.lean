import OMAStatements.S_mse_112698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_112698.main := by
  have h1x : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have h6 : Filter.Tendsto (fun x : ℝ => (6 : ℝ) ^ (1 / x) * 13) Filter.atTop (nhds 13) := by
    have h := ((Real.continuousAt_const_rpow (by norm_num : (6 : ℝ) ≠ 0)).tendsto.comp h1x).mul_const 13
    rw [Real.rpow_zero, one_mul] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hl : (13 : ℝ) ^ x ≤ (2 : ℝ) ^ x + (3 : ℝ) ^ x + (5 : ℝ) ^ x + (7 : ℝ) ^ x + (11 : ℝ) ^ x + (13 : ℝ) ^ x := by
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) x, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) x,
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) x, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 7) x,
        Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 11) x]
    calc (13 : ℝ) = ((13 : ℝ) ^ x) ^ (1 / x) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 13), mul_one_div_cancel hx.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hl (by positivity)
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have a2 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 13) hx.le
    have a3 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 13) hx.le
    have a5 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) ≤ 13) hx.le
    have a7 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 13) hx.le
    have a11 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : (11 : ℝ) ≤ 13) hx.le
    have hu : (2 : ℝ) ^ x + (3 : ℝ) ^ x + (5 : ℝ) ^ x + (7 : ℝ) ^ x + (11 : ℝ) ^ x + (13 : ℝ) ^ x ≤ 6 * (13 : ℝ) ^ x := by
      linarith
    calc _ ≤ (6 * (13 : ℝ) ^ x) ^ (1 / x) := Real.rpow_le_rpow (by positivity) hu (by positivity)
      _ = (6 : ℝ) ^ (1 / x) * 13 := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 13),
            mul_one_div_cancel hx.ne', Real.rpow_one]
