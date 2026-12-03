import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1.H2 := by
  intro b A C
  let p : Polynomial ℝ :=
    Polynomial.C C * (Polynomial.C 2 + Polynomial.C (b : ℝ) * Polynomial.X) ^ A
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlog
  have hcost := ((p.tendsto_div_exp_atTop.comp hloglog).eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hlog.eventually_ge_atTop 1, hcost] with N hN hc
  have hpos : 0 < log (N : ℝ) := lt_of_lt_of_le zero_lt_one hN
  refine ⟨b * log (log (N : ℝ)), mul_nonneg (by positivity) (log_nonneg hN), ?_, ?_⟩
  · rw [exp_nat_mul, exp_log hpos]
  · change p.eval (log (log (N : ℝ))) / exp (log (log (N : ℝ))) < 1 at hc
    simpa [p, exp_log hpos] using (div_lt_iff₀ (exp_pos _)).mp hc
