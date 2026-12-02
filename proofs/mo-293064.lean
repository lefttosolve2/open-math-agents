import OMAStatements.S_mo_293064

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk hev
  obtain ⟨j, rfl⟩ := hev
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have e1 : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : m + 1 + (m + 1) - 2 = 2 * m := by omega
  rw [e1, e2]
  have hk1 : ((m + 1 + (m + 1) : ℕ) : ℝ) - 1 = 2 * m + 1 := by push_cast; ring
  have hk1z : ((m + 1 + (m + 1) : ℕ) : ℤ) - 1 = 2 * m + 1 := by push_cast; ring
  have hk2z : ((m + 1 + (m + 1) : ℕ) : ℤ) - 2 = 2 * m := by push_cast; ring
  rw [hk1, hk1z, hk2z]
  set P : ℕ := 2 ^ (2 * m) with hP
  have hPr : (2 : ℝ) ^ (2 * m + 1) = 2 * (P : ℝ) := by rw [hP]; push_cast; ring
  have hPz : (2 : ℤ) ^ (2 * m + 1) = 2 * (P : ℤ) := by rw [hP]; push_cast; ring
  have hPz' : (2 : ℤ) ^ (2 * m) = (P : ℤ) := by rw [hP]; push_cast; ring
  set Q : ℤ := (2 * m + 1) * P + m with hQ
  have hnum : ((2 : ℤ) ^ (2 * m + 1) + 1) * (2 * m + 1) - 1 = 2 * Q := by
    rw [hPz, hQ]; ring
  have hdiv : (((2 : ℤ) ^ (2 * m + 1) + 1) * (2 * m + 1) - 1) / 2 = Q := by
    rw [hnum]; omega
  refine ⟨?_, ?_, ?_⟩
  · apply Int.floor_mono
    have hN : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) + 1 := by positivity
    have hlog : (2 * m + 1 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (2 * m + 1) + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hN]
      rw [show ((2 * m + 1 : ℝ)) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      linarith
    have := mul_le_mul_of_nonneg_left hlog hN.le
    linarith
  · rw [hdiv, Int.floor_eq_iff, hPr]
    have hQr : (Q : ℝ) = (2 * m + 1) * P + m := by rw [hQ]; push_cast; ring
    rw [hQr]
    constructor <;> nlinarith
  · rw [hdiv, hPz', hQ]
    have : (2 * (m : ℤ)) / 2 = m := by omega
    rw [this]
