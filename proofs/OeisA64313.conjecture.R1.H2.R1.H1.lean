import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB_nonneg : 0 ≤ (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12 := by
    have h1 : Real.pi ^ 2 < 16 := by nlinarith
    have h2 : 25 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hden : (0 : ℝ) < 12 * Real.pi := by positivity
    have hnum : 0 ≤ 3 * (n : ℝ) ^ 2 - Real.pi ^ 2 := by nlinarith
    have heq : (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12 = (3 * (n : ℝ) ^ 2 - Real.pi ^ 2) / (12 * Real.pi) := by
      field_simp [hpi_pos.ne']
      ring
    rw [heq]
    exact div_nonneg hnum hden.le
  set B : ℝ := (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12
  have hfl_nonneg : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB_nonneg
  set k : ℕ := Int.toNat ⌊B⌋
  have hk_eq : (k : ℝ) = (⌊B⌋ : ℝ) := by
    have : (k : ℤ) = ⌊B⌋ := Int.toNat_of_nonneg hfl_nonneg
    exact_mod_cast this
  have hk_le_B : (k : ℝ) ≤ B := by
    rw [hk_eq]
    exact Int.floor_le B
  have hcond : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    have hden : (0 : ℝ) < 12 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_left hk_le_B hden.le
    have heq : 12 * Real.pi * B = 3 * (n : ℝ) ^ 2 - Real.pi ^ 2 := by
      simp only [B]
      field_simp [hpi_pos.ne']
      ring
    linarith
  have hbound := h n k hn hcond
  rw [Int.fract, ← hk_eq]
  have hden2 : (0 : ℝ) < 12000 * Real.pi * (n : ℝ) ^ 2 := by positivity
  have hlhs_eq : (181 / 1000 / (n : ℝ) ^ 2) * (12000 * Real.pi * (n : ℝ) ^ 2) = 2172 * Real.pi := by
    field_simp [hpi_pos.ne', (by nlinarith : (n : ℝ) ≠ 0)]
    ring
  have hrhs_eq : (B - (k : ℝ)) * (12000 * Real.pi * (n : ℝ) ^ 2) =
      3000 * (n : ℝ) ^ 4 - 1000 * (n : ℝ) ^ 2 * (12 * Real.pi * (k : ℝ) + Real.pi ^ 2) := by
    simp only [B]
    field_simp [hpi_pos.ne']
    ring
  nlinarith
