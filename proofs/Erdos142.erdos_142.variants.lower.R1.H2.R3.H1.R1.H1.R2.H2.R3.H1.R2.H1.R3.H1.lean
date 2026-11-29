import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro N s C B hC hB hs hle hlog
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdiv : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [one_le_div hs_pos]
    exact_mod_cast hle
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) / (s : ℝ)) := Real.log_nonneg hdiv
  have h2le : (2 : ℝ) ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) := by linarith
  have hpow : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
      calc
        (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
        _ ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := pow_le_pow_left₀ (by norm_num) h2le B
    simpa using h1
  have harg6 : (6 : ℝ) ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by nlinarith
  have hlog6 : (6 : ℝ) ≤ Real.log (N : ℝ) := le_trans harg6 hlog
  have he6 : (128 : ℝ) < Real.exp 6 := by
    have he6_eq : Real.exp 6 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h4 : (53 : ℝ) < Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
    rw [he6_eq]
    nlinarith
  have hN128_r : (128 : ℝ) < (N : ℝ) := by
    have h1 : Real.exp 6 ≤ (N : ℝ) := by
      rw [← Real.exp_log hN_pos]
      exact Real.exp_le_exp.mpr hlog6
    exact lt_of_lt_of_le he6 h1
  have hN128 : 128 ≤ N := Nat.le_of_lt (by exact_mod_cast hN128_r)
  refine ⟨hN128, ?_⟩
  have hnat : N ≤ 5 * (N / 4) := by omega
  have hN4_pos : (0 : ℝ) < ((N / 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N / 4 by omega)
  have hN_le : (N : ℝ) ≤ Real.exp 6 * ((N / 4 : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ 5 * ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hlog_le : Real.log (N : ℝ) ≤ 6 + Real.log ((N / 4 : ℕ) : ℝ) := by
    have h1 := Real.log_le_log hN_pos hN_le
    rw [Real.log_mul (Real.exp_pos 6).ne' hN4_pos.ne', Real.log_exp] at h1
    exact h1
  linarith
