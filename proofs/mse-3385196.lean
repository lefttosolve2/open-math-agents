import OMAStatements.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hk
  simp only [OMA.S_mse_3385196.similarity, Nat.gcd_one_left] at hk
  have hS' : (S:ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  have h2 : (1:ℚ) + ((2*S : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at hk h2
  field_simp at hk
  have hk' : 4 * S ^ 2 = k * (1 + 2 * S) := by
    have : ((4 * S ^ 2 : ℕ) : ℚ) = ((k * (1 + 2 * S) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hd : (1 + 2 * S) ∣ 4 * S ^ 2 := ⟨k, by rw [hk']; ring⟩
  have hd2 : (1 + 2 * S) ∣ (1 + 2 * S) * (2 * S - 1) + 1 := by
    have : (1 + 2 * S) * (2 * S - 1) + 1 = 4 * S ^ 2 := by
      zify [show 1 ≤ 2 * S by omega]; ring
    rwa [this]
  have := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd2
  have := Nat.le_of_dvd one_pos this
  omega
