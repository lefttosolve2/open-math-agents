import OMAStatements.S_mse_1632558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1632558.main := by
  have hz : Filter.Tendsto (fun n : ℕ => 6 / Real.sqrt n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Filter.Tendsto (fun n : ℕ => Real.exp (6 / Real.sqrt n)) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hz
    rw [Real.exp_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hb : 1 ≤ ((n : ℝ) + 1) / ((n : ℝ) - 2) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact Real.one_le_rpow hb (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hd' := hd.ne'
    have hbpos : 0 < ((n : ℝ) + 1) / ((n : ℝ) - 2) := div_pos (by linarith) hd
    rw [Real.rpow_def_of_pos hbpos]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (((n : ℝ) + 1) / ((n : ℝ) - 2)) ≤ 3 / ((n : ℝ) - 2) := by
      have h := Real.log_le_sub_one_of_pos hbpos
      have e : ((n : ℝ) + 1) / ((n : ℝ) - 2) - 1 = 3 / ((n : ℝ) - 2) := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      linarith
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
    calc Real.log (((n : ℝ) + 1) / ((n : ℝ) - 2)) * Real.sqrt n ≤ 3 / ((n : ℝ) - 2) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hlog hs.le
      _ ≤ 6 / Real.sqrt n := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hs]
          nlinarith
