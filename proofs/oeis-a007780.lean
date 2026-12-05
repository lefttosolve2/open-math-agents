import OMAStatements.S_oeis_a007780
import Mathlib

open OMA.S_oeis_a007780
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a007780.main := by
  have hq : ∀ F : PowerSeries ℤ, F * (1 - 3 * X ^ 2) = F - C (3 : ℤ) * (F * X ^ 2) := by
    intro F; simp only [map_ofNat, map_one, pow_one]; ring
  have hr : (X * (1 + 2 * X - 7 * X ^ 5 - 9 * X ^ 6 - 13 * X ^ 7 - 27 * X ^ 8 - 30 * X ^ 9 - 27 * X ^ 10 - 9 * X ^ 11 - 75 * X ^ 13 - 243 * X ^ 14 - 18 * X ^ 15) : PowerSeries ℤ) = X ^ 1 + C (2 : ℤ) * X ^ 2 - C (7 : ℤ) * X ^ 6 - C (9 : ℤ) * X ^ 7 - C (13 : ℤ) * X ^ 8 - C (27 : ℤ) * X ^ 9 - C (30 : ℤ) * X ^ 10 - C (27 : ℤ) * X ^ 11 - C (9 : ℤ) * X ^ 12 - C (75 : ℤ) * X ^ 14 - C (243 : ℤ) * X ^ 15 - C (18 : ℤ) * X ^ 16 := by
    simp only [map_ofNat, map_one, pow_one]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C_mul_X_pow, coeff_X_pow, coeff_one, coeff_C]
  by_cases hn : n < 17
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, show m + 17 - 2 = m + 15 by omega]
    simp only [sub_zero, add_zero, zero_add, mul_zero]; rw [a]; ring
