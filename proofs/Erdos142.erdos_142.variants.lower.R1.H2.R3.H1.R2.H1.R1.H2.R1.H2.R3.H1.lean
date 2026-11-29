import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R3.H1 := by
  intro N s K A hK hA hs hle hlog
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h3 : (3 : ℝ) ≤ 3 / ((s : ℝ) / (N : ℝ)) := by
    have h1 : (s : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hle)
    have hpos : (0 : ℝ) < (s : ℝ) / (N : ℝ) := div_pos hs_pos hN_pos
    rw [le_div_iff₀ hpos]
    linarith
  have hlog1 : (1 : ℝ) < Real.log (3 / ((s : ℝ) / (N : ℝ))) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3)
  have hpow1 : (1 : ℝ) ≤ Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A :=
    Real.one_le_rpow hlog1.le (by linarith)
  have harg4 : (4 : ℝ) ≤ K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A := by nlinarith
  have hlog5 : (5 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have he4 : (48 : ℝ) < Real.exp 4 := by
    have he4_eq : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rw [he4_eq]
    nlinarith
  have hN48_r : (48 : ℝ) < (N : ℝ) := by
    have h1 : Real.exp 4 ≤ (N : ℝ) := by
      rw [← Real.exp_log hN_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    exact lt_of_lt_of_le he4 h1
  have hN48 : 48 ≤ N := Nat.le_of_lt (by exact_mod_cast hN48_r)
  refine ⟨hN48, ?_⟩
  have hexp_le : Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) ≤ 1 / 48 := by
    have h1 : Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp 4)⁻¹ ≤ (48 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he4.le
    simpa [one_div] using le_trans h1 h2
  have hnat : N ≤ 48 * ((N - 2) / 3) := by omega
  have hreal : (N : ℝ) ≤ 48 * (((N - 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    (N : ℝ) * Real.exp (-K * Real.log (3 / ((s : ℝ) / (N : ℝ))) ^ A)
        ≤ (N : ℝ) * (1 / 48) := mul_le_mul_of_nonneg_left hexp_le hN_pos.le
    _ ≤ (((N - 2) / 3 : ℕ) : ℝ) := by linarith
