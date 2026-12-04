import OMAReductions.R_Green60_green_60_R2

open scoped Pointwise

theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, hA⟩
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨1 / (k : ℝ), by positivity, fun A hsq hcard => ?_⟩
  have hnat : ((A.card ^ (k + 1) : ℕ) : ℝ) ≤ (((A + A).card ^ k : ℕ) : ℝ) := by
    exact_mod_cast hA A hsq hcard
  push_cast at hnat
  have hpow : ((A.card : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ ((A + A).card : ℝ) ^ k := by
    rw [← Real.rpow_natCast ((A.card : ℝ) ^ (1 + 1 / (k : ℝ))) k,
      ← Real.rpow_mul (Nat.cast_nonneg A.card)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
    exact hnat
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg _) hpow
