import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

/-! The exponential factor is at least the fourth power of the logarithm's argument. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H1 := by
  intro N s A B hA hB hs hsN hN
  let x : ℝ := 4 * (N : ℝ) / (s : ℝ)
  change Real.exp (A * Real.log x ^ B) ≤ (N : ℝ) at hN
  change 48 ≤ N ∧ (N : ℝ) / Real.exp (A * Real.log x ^ B) ≤
    (((N - 2) / 3 : ℕ) : ℝ)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hx : 4 ≤ x := (le_div_iff₀ hs').mpr (by linarith)
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr
    (Real.exp_one_lt_three.le.trans ((by norm_num : (3 : ℝ) ≤ 4).trans hx))
  have hpow : Real.log x ≤ Real.log x ^ B := Real.self_le_rpow_of_one_le hlog hB
  have hmul : 4 * Real.log x ≤ A * Real.log x ^ B :=
    mul_le_mul hA hpow (by linarith) (by linarith)
  have hfourth : Real.exp (4 * Real.log x) = x ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat, Real.exp_log hxpos] using Real.exp_nat_mul (Real.log x) 4
  have hfactor : (256 : ℝ) ≤ Real.exp (A * Real.log x ^ B) := by
    calc
      (256 : ℝ) = 4 ^ (4 : ℕ) := by norm_num
      _ ≤ x ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hx _
      _ = Real.exp (4 * Real.log x) := hfourth.symm
      _ ≤ _ := Real.exp_le_exp.mpr hmul
  have hlarge : 256 ≤ N := by exact_mod_cast hfactor.trans hN
  have hquot : N ≤ 4 * ((N - 2) / 3) := by omega
  have hquot' : (N : ℝ) ≤ 4 * (((N - 2) / 3 : ℕ) : ℝ) := by exact_mod_cast hquot
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ (N : ℝ) / 256 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hfactor
    _ ≤ _ := by linarith

