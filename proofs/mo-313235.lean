import OMAStatements.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hLower hUpper
  have hL : 0 < L := Real.pi_pos.trans hLower
  constructor
  · have hRatio : Real.pi / L < 1 :=
      (div_lt_iff₀ hL).2 (by simpa only [one_mul] using hLower)
    apply sub_neg.mpr
    simpa only [one_pow] using
      (sq_lt_sq₀ (div_nonneg Real.pi_pos.le hL.le) zero_le_one).2 hRatio
  · intro n hn
    have hnReal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hLength : L < (n : ℝ) * Real.pi :=
      hUpper.trans_le (mul_le_mul_of_nonneg_right hnReal Real.pi_pos.le)
    have hRatio : 1 < (n : ℝ) * Real.pi / L :=
      (lt_div_iff₀ hL).2 (by simpa only [one_mul] using hLength)
    apply sub_nonneg.mpr
    simpa only [one_pow] using
      (sq_le_sq₀ zero_le_one (zero_lt_one.trans hRatio).le).2 hRatio.le
