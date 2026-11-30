import OMAStatements.S_oeis_a230549
import Mathlib

open OMA.S_oeis_a230549
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a230549.main := by
  have hq : ∀ F : PowerSeries ℤ, F * ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2)) = F - F * X ^ 2 - F * X ^ 3 + F * X ^ 5 - F * X ^ 6 + F * X ^ 8 + F * X ^ 9 - F * X ^ 11 := by
    intro F; ring
  have hr : (X ^ 2 * (-3 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 5 * X + 4) : PowerSeries ℤ) = C (4 : ℤ) * X ^ 2 + C (5 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 4 + C (4 : ℤ) * X ^ 5 - C (1 : ℤ) * X ^ 6 + C (4 : ℤ) * X ^ 7 + C (8 : ℤ) * X ^ 8 + C (3 : ℤ) * X ^ 9 - C (4 : ℤ) * X ^ 10 - C (3 : ℤ) * X ^ 12 := by
    simp only [map_ofNat, map_one]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk]
  have d2 : ∀ q r j : ℕ, (6 * q + r + j) / 2 = 3 * q + (r + j) / 2 := by omega
  have d3 : ∀ q r j : ℕ, (6 * q + r + j) / 3 = 2 * q + (r + j) / 3 := by omega
  have m2 : ∀ q r j : ℕ, (6 * q + r + j) % 2 = (r + j) % 2 := by omega
  have m3 : ∀ q r j : ℕ, (6 * q + r + j) % 3 = (r + j) % 3 := by omega
  by_cases hn : n < 13
  · interval_cases n <;> simp [a, patterns]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    simp
    obtain ⟨q, r, hr6, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * q + r := ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 6).symm⟩
    interval_cases r <;> (simp only [a, patterns, d2, d3, m2, m3]; norm_num; ring)
