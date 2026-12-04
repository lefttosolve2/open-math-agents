import OMAReductions.R_Erdos1086_erdos_1086_variants_raz_sharir_R2

theorem OMA.solution : OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2.H1 := by
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ (1 / 9 : ℝ)) (Filter.Eventually.of_forall fun n => ?_)
  have h1 : ((Erdos1086.g n : ℕ) : ℝ) ^ 9 ≤ (C : ℝ) * (n : ℝ) ^ 20 := by exact_mod_cast hC n
  have hb : ((Erdos1086.g n : ℕ) : ℝ) ^ 9 ≤ ((C : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (20 / 9 : ℝ)) ^ 9 := by
    rw [mul_pow, ← Real.rpow_natCast ((C : ℝ) ^ (1 / 9 : ℝ)) 9,
      ← Real.rpow_natCast ((n : ℝ) ^ (20 / 9 : ℝ)) 9, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
    exact_mod_cast h1
  have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact hle
