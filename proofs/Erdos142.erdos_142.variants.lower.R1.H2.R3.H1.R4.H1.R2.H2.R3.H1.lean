import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H1 := by
  intro N s A B hA hB hs hle hexp
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsN : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  have h4 : (4 : ℝ) ≤ 4 * (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    linarith
  have hlog1 : (1 : ℝ) < Real.log (4 * (N : ℝ) / (s : ℝ)) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h4)
  have hpow1 : (1 : ℝ) ≤ Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B :=
    Real.one_le_rpow hlog1.le (by linarith)
  have harg5 : (5 : ℝ) ≤ A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B := by nlinarith
  have he5 : (128 : ℝ) < Real.exp 5 := by
    have he5_eq : Real.exp 5 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have h4p : (53 : ℝ) < Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
    rw [he5_eq]
    nlinarith
  have hexp128 : (128 : ℝ) < Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) :=
    lt_of_lt_of_le he5 (Real.exp_le_exp.mpr harg5)
  have hN128_r : (128 : ℝ) < (N : ℝ) := lt_of_lt_of_le hexp128 hexp
  have hN128 : 128 ≤ N := Nat.le_of_lt (by exact_mod_cast hN128_r)
  refine ⟨hN128, ?_⟩
  have hnat : N ≤ 128 * (N / 4) := by omega
  have hreal : (N : ℝ) ≤ 128 * ((N / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc
    (N : ℝ) ≤ 128 * ((N / 4 : ℕ) : ℝ) := hreal
    _ ≤ Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) * ((N / 4 : ℕ) : ℝ) := by gcongr
    _ = ((N / 4 : ℕ) : ℝ) * Real.exp (A * Real.log (4 * (N : ℝ) / (s : ℝ)) ^ B) := mul_comm _ _
