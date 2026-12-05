import OMAStatements.S_mse_800219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_800219.main := by
  have hc : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using hc.sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hc
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hle : 1 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hpos 2)]
      nlinarith
    have ha : (-2 : ℝ) ≤ -(1 / (n : ℝ) ^ 2) := by linarith
    have h := one_add_mul_le_pow ha n
    have e : (n : ℝ) * (1 / (n : ℝ) ^ 2) = 1 / n := by
      rw [mul_one_div, div_eq_div_iff (pow_pos hpos 2).ne' hpos.ne']
      ring
    rw [mul_neg, e, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hle : 1 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hpos 2)]
      nlinarith
    have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)
