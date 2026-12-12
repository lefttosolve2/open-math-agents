import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2.H2.lean (via LTS Wiki)

/-! A stretched exponential eventually dominates every constant multiple of the square. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1.H2 := by
  intro b C hb _
  have h := (tendsto_exp_div_rpow_atTop (2 / b)).comp
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_gt_atTop C, eventually_gt_atTop (0 : ℕ)] with j hj hpos
  change C < Real.exp ((j : ℝ) ^ b) / ((j : ℝ) ^ b) ^ (2 / b) at hj
  rw [← Real.rpow_mul (by positivity), show b * (2 / b) = 2 by field_simp [hb.ne'],
    Real.rpow_two] at hj
  exact (lt_div_iff₀ (by positivity)).mp hj
