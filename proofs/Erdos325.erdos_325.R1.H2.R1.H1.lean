import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1

-- Step Erdos325.erdos_325.R1.H2.R1.H1: hypothesis H1 of reduction Erdos325.erdos_325.R1.H2.R1
-- Credit: @zyuze7443-design
-- H1 := ∀ f : ℕ → ℕ, (∃ m A : ℕ, 1 ≤ m ∧   ∀ B : ℕ, f B ^ m ≤ A * B ^ (3 * m - 1)) →     ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ B : ℕ, (f B : ℝ) ≤ C * (B : ℝ) ^ (3 - δ)

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  intro f ⟨m, A, hm, hB⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  refine ⟨1 / (m : ℝ), by positivity, (A : ℝ) ^ (1 / (m : ℝ)), fun B => ?_⟩
  have hR : ((f B ^ m : ℕ) : ℝ) ≤ ((A * B ^ (3 * m - 1) : ℕ) : ℝ) := Nat.cast_le.mpr (hB B)
  push_cast at hR
  have hpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg (f B)) m) hR
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hlhs : ((f B : ℝ) ^ m) ^ (1 / (m : ℝ)) = (f B : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_ne,
      Real.rpow_one]
  have hexp : ((3 * m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = 3 - 1 / (m : ℝ) := by
    have hsub : ((3 * m - 1 : ℕ) : ℝ) = 3 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub]
    field_simp [hm_ne]
  have hrhs : ((A : ℝ) * (B : ℝ) ^ (3 * m - 1)) ^ (1 / (m : ℝ)) =
      (A : ℝ) ^ (1 / (m : ℝ)) * (B : ℝ) ^ (3 - 1 / (m : ℝ)) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), hexp]
  rw [hlhs, hrhs] at hpow
  exact hpow

