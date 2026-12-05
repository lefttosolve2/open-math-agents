import OMAStatements.S_mo_468368

open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  -- Gelfand's formula: (‖A ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) → spectralRadius ℂ A
  have htend := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
  have hle_norm : (spectralRadius ℂ A).toReal ≤ ‖A‖ := by
    have hle_enn : spectralRadius ℂ A ≤ (‖A‖₊ : ℝ≥0∞) := by
      refine le_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpow : ‖A ^ n‖₊ ≤ ‖A‖₊ ^ n := nnnorm_pow_le' A hn
      have h1 : ((‖A ^ n‖₊ : ℝ≥0∞)) ≤ ((‖A‖₊ : ℝ≥0∞)) ^ n := by
        exact_mod_cast hpow
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc ((‖A ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ))
          ≤ (((‖A‖₊ : ℝ≥0∞)) ^ n) ^ (1 / (n : ℝ)) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ((‖A‖₊ : ℝ≥0∞)) ^ ((n : ℝ) * (1 / (n : ℝ))) := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        _ = (‖A‖₊ : ℝ≥0∞) := by rw [mul_one_div_cancel hpos.ne', ENNReal.rpow_one]
    have hne_top : (‖A‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    simpa [ENNReal.coe_toReal] using ENNReal.toReal_mono hne_top hle_enn
  constructor
  · intro hgap
    by_contra hno
    push Not at hno
    have heq_pow : ∀ n : ℕ, 1 ≤ n → ‖A ^ n‖₊ = ‖A‖₊ ^ n := by
      intro n hn
      apply le_antisymm
      · exact nnnorm_pow_le' A hn
      · exact_mod_cast hno n hn
    have hconst : Filter.Tendsto (fun n : ℕ => ((‖A ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (‖A‖₊ : ℝ≥0∞)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [heq_pow n hn]
      push_cast
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one]
    have hsr : spectralRadius ℂ A = (‖A‖₊ : ℝ≥0∞) := tendsto_nhds_unique htend hconst
    rw [hsr] at hgap
    simp at hgap
  · rintro ⟨n, hn, hlt⟩
    -- Along subsequence k * n, ‖A ^ (k * n)‖₊^(1/(k*n)) ≤ ‖A ^ n‖₊^(1/n) < ‖A‖₊
    have hsub_tend : Filter.Tendsto (fun k : ℕ => ((‖A ^ (k * n)‖₊ : ℝ≥0∞)) ^ (1 / ((k * n : ℕ) : ℝ)))
        Filter.atTop (nhds (spectralRadius ℂ A)) :=
      htend.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.mul_le_mul_right n hab)
        (fun b => ⟨b, Nat.le_mul_of_pos_right b hn⟩))
    have hsr_le : spectralRadius ℂ A ≤ ((‖A ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)) := by
      refine le_of_tendsto hsub_tend ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hpow : ‖A ^ (k * n)‖₊ ≤ ‖A ^ n‖₊ ^ k := by
        rw [mul_comm, pow_mul]
        exact nnnorm_pow_le' (A ^ n) hk
      have h1 : ((‖A ^ (k * n)‖₊ : ℝ≥0∞)) ≤ ((‖A ^ n‖₊ : ℝ≥0∞)) ^ k := by exact_mod_cast hpow
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc ((‖A ^ (k * n)‖₊ : ℝ≥0∞)) ^ (1 / ((k * n : ℕ) : ℝ))
          ≤ (((‖A ^ n‖₊ : ℝ≥0∞)) ^ k) ^ (1 / ((k * n : ℕ) : ℝ)) :=
            ENNReal.rpow_le_rpow h1 (by positivity)
        _ = ((‖A ^ n‖₊ : ℝ≥0∞)) ^ ((k : ℝ) * (1 / ((k : ℝ) * (n : ℝ)))) := by
            push_cast; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        _ = ((‖A ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)) := by
            congr 1; field_simp [hk_pos.ne', hn_pos.ne']
    have hne_top : ((‖A ^ n‖₊ : ℝ≥0∞)) ^ (1 / (n : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    have hreal : (spectralRadius ℂ A).toReal ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) := by
      have h1 := ENNReal.toReal_mono hne_top hsr_le
      rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal] at h1
      exact h1
    have hlt_root : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ‖A‖ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hA_nonneg : 0 ≤ ‖A‖ := norm_nonneg A
      calc ‖A ^ n‖ ^ (1 / (n : ℝ)) < (‖A‖ ^ n) ^ (1 / (n : ℝ)) :=
            Real.rpow_lt_rpow (norm_nonneg _) hlt (by positivity)
        _ = ‖A‖ ^ ((n : ℝ) * (1 / (n : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA_nonneg]
        _ = ‖A‖ := by rw [mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    linarith
