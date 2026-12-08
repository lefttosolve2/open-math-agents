import OMAStatements.S_mse_28166
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_28166.main := by
  intro a b hb hab
  have ha : 0 < a := by linarith
  have hba : b / a < 1 := by
    rw [div_lt_one ha]
    exact hab
  have hc0 : 0 < 1 - b / a := by linarith
  have hc : Filter.Tendsto (fun n : ℕ => (1 - b / a) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have h2 : Filter.Tendsto (fun n : ℕ => (1 - b / a) ^ (1 / (n : ℝ))) Filter.atTop (nhds ((1 - b / a) ^ (0 : ℝ))) :=
      ((Real.continuousAt_const_rpow hc0.ne').tendsto).comp h1
    rwa [Real.rpow_zero] at h2
  have hL : Filter.Tendsto (fun n : ℕ => a * (1 - b / a) ^ (1 / (n : ℝ))) Filter.atTop (nhds a) := by
    have h3 := hc.const_mul a
    rwa [mul_one] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hle : a ^ (m + 1) * (1 - b / a) ≤ a ^ (m + 1) - b ^ (m + 1) := by
      have h1 : a ^ (m + 1) * (1 - b / a) = a ^ (m + 1) - a ^ m * b := by
        rw [pow_succ]
        have ha' := ha.ne'
        first
        | (field_simp; ring)
        | field_simp
      have h2 : b ^ m ≤ a ^ m := pow_le_pow_left₀ hb.le hab.le m
      rw [h1, pow_succ b m]
      nlinarith [mul_le_mul_of_nonneg_right h2 hb.le]
    calc a * (1 - b / a) ^ (1 / ((m + 1 : ℕ) : ℝ))
        = (a ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) * (1 - b / a) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast ha.le (by omega)]
      _ = (a ^ (m + 1) * (1 - b / a)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := (Real.mul_rpow (pow_pos ha _).le hc0.le).symm
      _ ≤ (a ^ (m + 1) - b ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg (pow_pos ha _).le hc0.le) hle (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsub : 0 ≤ a ^ n - b ^ n := sub_nonneg.mpr (pow_le_pow_left₀ hb.le hab.le n)
    calc (a ^ n - b ^ n) ^ (1 / (n : ℝ)) ≤ (a ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hsub (by linarith [pow_pos hb n]) (by positivity)
      _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha.le (by omega)]
