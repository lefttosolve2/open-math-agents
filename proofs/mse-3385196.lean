import OMAStatements.S_mse_3385196
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hk
  unfold OMA.S_mse_3385196.similarity at hk
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  simp only [Nat.gcd_one_left, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hk
  field_simp at hk
  have h1 : (4 * S * S : ℤ) = k * (2 * S + 1) := by
    have : ((4 * S * S : ℤ) : ℚ) = ((k * (2 * S + 1) : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have h2 : (2 * (S : ℤ) + 1) ∣ 1 := by
    have h3 : (2 * (S : ℤ) + 1) ∣ 4 * S * S := ⟨k, by linarith⟩
    have h4 : (2 * (S : ℤ) + 1) ∣ (2 * S - 1) * (2 * S + 1) := dvd_mul_left _ _
    have := dvd_sub h3 h4
    have e : (4 * (S : ℤ) * S) - (2 * S - 1) * (2 * S + 1) = 1 := by ring
    rwa [e] at this
  have := Int.le_of_dvd one_pos h2
  omega