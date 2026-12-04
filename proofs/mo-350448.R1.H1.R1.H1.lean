import OMAReductions.R_mo_350448_R1_H1_R1

open OMA.S_mo_350448

theorem OMA.solution : OMA.R_mo_350448_R1_H1_R1.H1 := by
  intro h
  obtain ⟨k, hk1, hk⟩ := h
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  refine ⟨1 / Real.sqrt (k : ℝ), by positivity, ?_⟩
  intro G _ _ hcomm
  have hle : (Fintype.card G : ℝ) ≤ (k : ℝ) * (Sid G : ℝ) ^ 2 := by
    exact_mod_cast hk G hcomm
  have hrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul hk_pos.le, Real.sqrt_sq (Nat.cast_nonneg _)] at hrt
  rw [one_div_mul_eq_div, div_le_iff₀ hsk_pos]
  linarith
