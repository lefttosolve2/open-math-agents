import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R2.H2.R1
-- Credit: @josusanmartin
-- Once log p exceeds C the extra logarithm absorbs the constant.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1.H1 := by
  intro C
  have hlog : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max C 1)] with p hp
  have hL1 : 1 ≤ Real.log p := le_trans (le_max_right _ _) hp
  have hLC : C ≤ Real.log p := le_trans (le_max_left _ _) hp
  have hL : 0 < Real.log p := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (0 : ℝ) ≤ (p : ℝ) * Real.log p ^ 5 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hLC h5]
