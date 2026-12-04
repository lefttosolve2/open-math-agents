import OMAStatements.S_mse_3565690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3565690.main := by
  rintro y ⟨m, hm⟩
  rcases y with n | n
  · simp only [Int.ofNat_eq_coe, zpow_natCast] at hm
    have h : m ^ 2 = 1 + 2020 ^ n := by exact_mod_cast hm
    have h3 : (2020 : ℤ) ^ n % 3 = 1 := by
      have := (show (2020 : ℤ) ≡ 1 [ZMOD 3] by decide).pow n
      simpa [Int.ModEq] using this
    have hm3 : m ^ 2 % 3 = 0 ∨ m ^ 2 % 3 = 1 := by
      have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [pow_two, Int.mul_emod, h]
    generalize m ^ 2 = t at h hm3
    generalize (2020 : ℤ) ^ n = u at h h3
    omega
  · rw [zpow_negSucc] at hm
    have hgt : (1 : ℚ) < 2020 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    have hpos : (0 : ℚ) < ((2020 : ℚ) ^ (n + 1))⁻¹ := by positivity
    have hlt : ((2020 : ℚ) ^ (n + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have h1 : (1 : ℚ) < (m : ℚ) ^ 2 := by linarith
    have h2 : (m : ℚ) ^ 2 < 2 := by linarith
    have h1' : 1 < m ^ 2 := by exact_mod_cast h1
    have h2' : m ^ 2 < 2 := by exact_mod_cast h2
    generalize m ^ 2 = t at h1' h2'
    omega
