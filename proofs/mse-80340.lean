import OMAStatements.S_mse_80340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_80340.main := by
  intro x y hx hy
  have hM : 0 < max x y := lt_max_of_lt_left hx
  have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have h' : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds ((2 : ℝ) ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto).comp h1
    rwa [Real.rpow_zero] at h'
  have hU : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ)) * max x y) Filter.atTop (nhds (max x y)) := by
    have h3 := h2.mul_const (max x y)
    rwa [one_mul] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hMn : (max x y) ^ n ≤ x ^ n + y ^ n := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        linarith [pow_pos hx n]
      · rw [max_eq_left h]
        linarith [pow_pos hy n]
    calc max x y = ((max x y) ^ n) ^ (1 / (n : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast hM.le (by omega)]
      _ ≤ (x ^ n + y ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (pow_pos hM n).le hMn (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : x ^ n + y ^ n ≤ 2 * (max x y) ^ n := by
      have h1 := pow_le_pow_left₀ hx.le (le_max_left x y) n
      have h2 := pow_le_pow_left₀ hy.le (le_max_right x y) n
      linarith
    calc (x ^ n + y ^ n) ^ (1 / (n : ℝ)) ≤ (2 * (max x y) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (add_pos (pow_pos hx n) (pow_pos hy n)).le hle (by positivity)
      _ = (2 : ℝ) ^ (1 / (n : ℝ)) * ((max x y) ^ n) ^ (1 / (n : ℝ)) := Real.mul_rpow (by norm_num) (pow_pos hM n).le
      _ = (2 : ℝ) ^ (1 / (n : ℝ)) * max x y := by
          rw [one_div, Real.pow_rpow_inv_natCast hM.le (by omega)]
