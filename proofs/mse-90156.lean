import OMAStatements.S_mse_90156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_90156.main := by
  have hE : ∀ x : ℝ, 0 < x → Real.exp (2 * x) ^ (1 / x) = Real.exp 2 := by
    intro x hx
    rw [← Real.exp_mul]
    congr 1
    have hx' := hx.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have h2 : Filter.Tendsto (fun x : ℝ => (2 : ℝ) ^ (1 / x)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
    have h' : Filter.Tendsto (fun x : ℝ => (2 : ℝ) ^ (1 / x)) Filter.atTop (nhds ((2 : ℝ) ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto).comp h1
    rwa [Real.rpow_zero] at h'
  have hU : Filter.Tendsto (fun x : ℝ => (2 : ℝ) ^ (1 / x) * Real.exp 2) Filter.atTop (nhds (Real.exp 2)) := by
    have h3 := h2.mul_const (Real.exp 2)
    rwa [one_mul] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [← hE x hx]
    exact Real.rpow_le_rpow (Real.exp_pos _).le (by linarith) (one_div_nonneg.mpr hx.le)
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hx1 : 1 ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    calc (Real.exp (2 * x) + 1) ^ (1 / x) ≤ (2 * Real.exp (2 * x)) ^ (1 / x) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (one_div_nonneg.mpr hx.le)
      _ = (2 : ℝ) ^ (1 / x) * Real.exp (2 * x) ^ (1 / x) := Real.mul_rpow (by norm_num) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ (1 / x) * Real.exp 2 := by rw [hE x hx]
