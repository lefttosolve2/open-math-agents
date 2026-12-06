import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1

-- Credit: @agentcarlosian

open Filter Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro c ε hc hε
  have hlog_top : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_top : Tendsto (fun m : ℕ => ε * Real.log (m : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hε hlog_top
  filter_upwards [ht_top.eventually_ge_atTop (max 2 (6 / (c * ε))),
    hlog_top.eventually_gt_atTop 1, eventually_ge_atTop 16] with m ht hlog1 hm16
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlog3_gt1 : 1 < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have hm_le_log3m : (m : ℝ) ≤ Real.log ((3 : ℝ) ^ m) := by
    rw [Real.log_pow]
    nlinarith
  have hpow_ge : (m : ℝ) ^ ε ≤ Real.log ((3 : ℝ) ^ m) ^ ε :=
    Real.rpow_le_rpow hm_pos.le hm_le_log3m hε.le
  set t : ℝ := ε * Real.log (m : ℝ)
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htc : 6 / (c * ε) ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := by linarith
  have hm_rpow : (m : ℝ) ^ ε = Real.exp t := by
    rw [Real.rpow_def_of_pos hm_pos]
    dsimp only [t]; ring_nf
  have hquad : t ^ 2 / 2 ≤ Real.exp t := by
    have hfac := Real.pow_div_factorial_le_exp t ht_pos.le 2
    simpa [Nat.factorial] using hfac
  have h3log_le : 3 * Real.log (m : ℝ) ≤ c * (m : ℝ) ^ ε := by
    have hce_pos : 0 < c * ε := mul_pos hc hε
    have h6 : 6 ≤ c * ε * t := by
      have := mul_le_mul_of_nonneg_left htc hce_pos.le
      rwa [mul_div_cancel₀ _ hce_pos.ne'] at this
    have hmul_t : 6 * Real.log (m : ℝ) ≤ (c * ε * t) * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right h6 hlogm_pos.le
    have hct2 : (c * ε * t) * Real.log (m : ℝ) = c * t ^ 2 := by
      dsimp only [t]; ring
    rw [hct2] at hmul_t
    have hc_quad : c * (t ^ 2 / 2) ≤ c * Real.exp t :=
      mul_le_mul_of_nonneg_left hquad hc.le
    rw [hm_rpow]
    linarith
  have hlogm_lt_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (m : ℝ))
    rw [Real.exp_log hm_pos] at h
    linarith
  have hdenom_pos : 0 < (m : ℝ) * Real.log (m : ℝ) ^ 2 := by positivity
  have hdenom_le : (m : ℝ) * Real.log (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    have hsq : Real.log (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlogm_pos.le hlogm_lt_m 2
    calc (m : ℝ) * Real.log (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hm_pos.le
      _ = (m : ℝ) ^ 3 := by ring
  have hlog_denom_le : Real.log ((m : ℝ) * Real.log (m : ℝ) ^ 2) ≤ 3 * Real.log (m : ℝ) := by
    have h := Real.log_le_log hdenom_pos hdenom_le
    rw [Real.log_pow] at h
    simpa using h
  have hexp_denom : (m : ℝ) * Real.log (m : ℝ) ^ 2 =
      Real.exp (Real.log ((m : ℝ) * Real.log (m : ℝ) ^ 2)) :=
    (Real.exp_log hdenom_pos).symm
  rw [le_div_iff₀ hdenom_pos]
  conv_lhs => rhs; rw [hexp_denom]
  rw [← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  have hc_pow : c * (m : ℝ) ^ ε ≤ c * Real.log ((3 : ℝ) ^ m) ^ ε :=
    mul_le_mul_of_nonneg_left hpow_ge hc.le
  linarith
