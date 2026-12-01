import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2

/-! Vacuous elimination of the small-density regime for `R1.H2.R3.H1.R4.H1.R2.H2`. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2.H2 := by
  refine ⟨3, 1, 1, le_refl 3, le_refl 1, zero_lt_one, ?_⟩
  intro N S hN _ _ hSpos hSsq hExp _ _ _ _
  exfalso
  have e : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have d : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have g : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
  have f : (S.card : ℝ) ^ 2 < (N : ℝ) := by exact_mod_cast hSsq
  have a : 0 < 4 * (N : ℝ) / (S.card : ℝ) := by positivity
  rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
    Real.exp_log a, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (S.card : ℝ) ^ 3)] at hExp
  have c : (S.card : ℝ) < (N : ℝ) := by nlinarith
  have b : (S.card : ℝ) ^ 3 < (N : ℝ) ^ 2 := by nlinarith
  nlinarith
