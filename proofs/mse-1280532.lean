import OMAStatements.S_mse_1280532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1280532.main := by
  have hz : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hc : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hz
    simp only [Real.rpow_zero] at h
    exact h
  have hlo := hc.const_mul (Real.exp 2)
  rw [mul_one] at hlo
  have hE : ∀ n : ℕ, 1 ≤ n → Real.exp (2 * n) ^ (1 / (n : ℝ)) = Real.exp 2 := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    rw [← Real.exp_mul]
    congr 1
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hE3 : ∀ n : ℕ, 1 ≤ n → 3 ≤ Real.exp (2 * n) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.add_one_le_exp (2 * (n : ℝ))
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h3 := hE3 n hn
    calc Real.exp 2 * (1 / 2 : ℝ) ^ (1 / (n : ℝ)) = (Real.exp (2 * n) * (1 / 2)) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow (Real.exp_pos _).le (by norm_num), hE n hn]
      _ ≤ (Real.exp (2 * n) - 1) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h3 := hE3 n hn
    calc (Real.exp (2 * n) - 1) ^ (1 / (n : ℝ)) ≤ Real.exp (2 * n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ = Real.exp 2 := hE n hn
