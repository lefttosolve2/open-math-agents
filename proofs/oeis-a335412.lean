import OMAStatements.S_oeis_a335412
import Mathlib

open OMA.S_oeis_a335412
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = (1 : ℤ) • (F * X ^ 0) + (-1 : ℤ) • (F * X ^ 1) + (-1 : ℤ) • (F * X ^ 2) + (1 : ℤ) • (F * X ^ 3) + (-1 : ℤ) • (F * X ^ 10) + (1 : ℤ) • (F * X ^ 11) + (1 : ℤ) • (F * X ^ 12) + (-1 : ℤ) • (F * X ^ 13) := by
    intro F; simp only [zsmul_eq_mul]; push_cast; ring
  have hr : (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) = (3 : ℤ) • X ^ 1 + (9 : ℤ) • X ^ 2 + (24 : ℤ) • X ^ 3 + (6 : ℤ) • X ^ 4 + (42 : ℤ) • X ^ 5 + (6 : ℤ) • X ^ 6 + (42 : ℤ) • X ^ 7 + (6 : ℤ) • X ^ 8 + (42 : ℤ) • X ^ 9 + (-30 : ℤ) • X ^ 10 + (75 : ℤ) • X ^ 11 + (33 : ℤ) • X ^ 12 + (-18 : ℤ) • X ^ 13 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_zsmul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk, smul_eq_mul]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp only [show 0 ≤ m + 14 from by omega, show 1 ≤ m + 14 from by omega, show 2 ≤ m + 14 from by omega, show 3 ≤ m + 14 from by omega, show 10 ≤ m + 14 from by omega, show 11 ≤ m + 14 from by omega, show 12 ≤ m + 14 from by omega, show 13 ≤ m + 14 from by omega, if_true, show m + 14 ≠ 1 from by omega, show m + 14 ≠ 2 from by omega, show m + 14 ≠ 3 from by omega, show m + 14 ≠ 4 from by omega, show m + 14 ≠ 5 from by omega, show m + 14 ≠ 6 from by omega, show m + 14 ≠ 7 from by omega, show m + 14 ≠ 8 from by omega, show m + 14 ≠ 9 from by omega, show m + 14 ≠ 10 from by omega, show m + 14 ≠ 11 from by omega, show m + 14 ≠ 12 from by omega, show m + 14 ≠ 13 from by omega, if_false, Nat.sub_zero, show m + 14 - 1 = m + 13 from by omega, show m + 14 - 2 = m + 12 from by omega, show m + 14 - 3 = m + 11 from by omega, show m + 14 - 10 = m + 4 from by omega, show m + 14 - 11 = m + 3 from by omega, show m + 14 - 12 = m + 2 from by omega, show m + 14 - 13 = m + 1 from by omega, mul_zero, add_zero, mul_one]
    simp only [a]
    ring
