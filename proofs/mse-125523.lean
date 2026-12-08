import OMAStatements.S_mse_125523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_125523.main := by
  have h1x : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have h10 : Filter.Tendsto (fun n : ℕ => (10 : ℝ) ^ (1 / (n : ℝ)) * 4) Filter.atTop (nhds 4) := by
    have h := ((Real.continuousAt_const_rpow (by norm_num : (10 : ℝ) ≠ 0)).tendsto.comp h1x).mul_const 4
    rw [Real.rpow_zero, one_mul] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h10 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (4 : ℝ) = ((4 : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_one_div_cancel hn'.ne',
            Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity)) (by positivity)
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn2 : (n : ℝ) ^ 2 ≤ 4 ^ n := by
      have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.le_of_lt n.lt_two_pow_self)
      calc (n : ℝ) ^ 2 ≤ (2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 ^ n := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    calc ((4 : ℝ) ^ n + 9 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) ≤ (10 * (4 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = (10 : ℝ) ^ (1 / (n : ℝ)) * 4 := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (4 : ℝ) n,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_one_div_cancel hn'.ne', Real.rpow_one]
