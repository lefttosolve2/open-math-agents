import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1

/-! For m >= 3, m + 3 <= m^2, so log(m + 3) <= 2 * log m, giving the factor-of-4 bound. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1.H1 := by
  intro m hm x hx
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogm3_pos : (0 : ℝ) < Real.log ((m : ℝ) + 3) := Real.log_pos (by linarith)
  have hsq_le : (m : ℝ) + 3 ≤ (m : ℝ) ^ 2 := by nlinarith
  have hlog_le : Real.log ((m : ℝ) + 3) ≤ 2 * Real.log (m : ℝ) := by
    calc Real.log ((m : ℝ) + 3)
        ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq_le
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; ring
  have hsq : Real.log ((m : ℝ) + 3) ^ 2 ≤ 4 * Real.log (m : ℝ) ^ 2 := by
    nlinarith
  have hden1 : (0 : ℝ) < (m : ℝ) * Real.log (m : ℝ) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hmul : (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 ≤ 4 * ((m : ℝ) * Real.log (m : ℝ) ^ 2) := by
    nlinarith
  nlinarith
