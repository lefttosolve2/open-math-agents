import OMAStatements.S_oeis_a335411
import Mathlib

open OMA.S_oeis_a335411
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a335411.main := by
  have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = F - (F * X ^ 1) - (F * X ^ 2) + (F * X ^ 3) - (F * X ^ 10) + (F * X ^ 11) + (F * X ^ 12) - (F * X ^ 13) := by
    intro F; simp only [map_ofNat, map_one, pow_one]; ring
  have hr : (X * (3 + 4 * X + 11 * X ^ 2 + 24 * X ^ 4 + 24 * X ^ 6 + 24 * X ^ 8 - 24 * X ^ 9 + 45 * X ^ 10 + 20 * X ^ 11 - 11 * X ^ 12) : PowerSeries ℤ) = C (3 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (11 : ℤ) * X ^ 3 + C (24 : ℤ) * X ^ 5 + C (24 : ℤ) * X ^ 7 + C (24 : ℤ) * X ^ 9 - C (24 : ℤ) * X ^ 10 + C (45 : ℤ) * X ^ 11 + C (20 : ℤ) * X ^ 12 - C (11 : ℤ) * X ^ 13 := by
    simp only [map_ofNat, map_one, pow_one]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C_mul_X_pow, coeff_X_pow, coeff_one, coeff_C]
  by_cases hn : n < 14
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
    simp only [sub_zero, add_zero, zero_add, mul_zero]; rw [a]; ring
