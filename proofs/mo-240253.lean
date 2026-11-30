import OMAStatements.S_mo_240253

open PowerSeries

lemma ie (m : ℕ) (hm : m ≠ 0) :
    (1 - X ^ m : PowerSeries ℚ)⁻¹ = mk fun t => if m ∣ t then 1 else 0 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hm])]
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp [hm]
  by_cases hmn : m ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    simp [hm]
  · simp [Nat.not_dvd_of_pos_of_lt h0 (not_le.1 hmn), hmn, h0.ne']

theorem OMA.solution : type_of% @OMA.S_mo_240253.main := by
  rw [ie 2 (by norm_num), ie 3 (by norm_num), ie 6 (by norm_num)]
  ext n
  have h6 : 6 ∣ n ↔ 2 ∣ n ∧ 3 ∣ n := by omega
  simp only [map_add, map_sub, coeff_mk]
  by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n <;> simp [h2, h3, h6]
