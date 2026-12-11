import OMAReductions.R_Green14_green_14_lower_bound_green_R1
open Real
open Filter Topology
theorem OMA.solution : OMA.R_Green14_green_14_lower_bound_green_R1.H2 := by
  intro c hc o
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with r hr
  rw [norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le, one_mul]
  apply exp_le_exp.mpr
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog : (1 : ℝ) ≤ log (r : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_three
    linarith
  have hpow : log (r : ℝ) ^ (4 / 3 - o r) ≤ log (r : ℝ) ^ (2 - o r) :=
    rpow_le_rpow_of_exponent_le hlog (by linarith)
  exact mul_le_mul_of_nonneg_left hpow hc.le
