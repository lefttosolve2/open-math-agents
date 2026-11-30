import OMAStatements.S_oeis_a101348
import Mathlib

open OMA.S_oeis_a101348
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2) = (1 : ℤ) • (F * X ^ 0) + (-1 : ℤ) • (F * X ^ 1) + (-1 : ℤ) • (F * X ^ 3) + (1 : ℤ) • (F * X ^ 4) + (2 : ℤ) • (F * X ^ 6) + (-2 : ℤ) • (F * X ^ 7) + (-2 : ℤ) • (F * X ^ 9) + (2 : ℤ) • (F * X ^ 10) + (1 : ℤ) • (F * X ^ 12) + (-1 : ℤ) • (F * X ^ 13) + (-1 : ℤ) • (F * X ^ 15) + (1 : ℤ) • (F * X ^ 16) := by
    intro F; simp only [zsmul_eq_mul]; push_cast; ring
  have hr : (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) : PowerSeries ℤ) = (1 : ℤ) • X ^ 1 + (1 : ℤ) • X ^ 3 + (-1 : ℤ) • X ^ 4 + (-2 : ℤ) • X ^ 5 + (2 : ℤ) • X ^ 6 + (-1 : ℤ) • X ^ 7 + (2 : ℤ) • X ^ 8 + (-1 : ℤ) • X ^ 9 + (1 : ℤ) • X ^ 10 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_zsmul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk, smul_eq_mul]
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    simp only [show 0 ≤ m + 16 from by omega, show 1 ≤ m + 16 from by omega, show 3 ≤ m + 16 from by omega, show 4 ≤ m + 16 from by omega, show 6 ≤ m + 16 from by omega, show 7 ≤ m + 16 from by omega, show 9 ≤ m + 16 from by omega, show 10 ≤ m + 16 from by omega, show 12 ≤ m + 16 from by omega, show 13 ≤ m + 16 from by omega, show 15 ≤ m + 16 from by omega, show 16 ≤ m + 16 from by omega, if_true, show m + 16 ≠ 1 from by omega, show m + 16 ≠ 3 from by omega, show m + 16 ≠ 4 from by omega, show m + 16 ≠ 5 from by omega, show m + 16 ≠ 6 from by omega, show m + 16 ≠ 7 from by omega, show m + 16 ≠ 8 from by omega, show m + 16 ≠ 9 from by omega, show m + 16 ≠ 10 from by omega, if_false, Nat.sub_zero, show m + 16 - 1 = m + 15 from by omega, show m + 16 - 3 = m + 13 from by omega, show m + 16 - 4 = m + 12 from by omega, show m + 16 - 6 = m + 10 from by omega, show m + 16 - 7 = m + 9 from by omega, show m + 16 - 9 = m + 7 from by omega, show m + 16 - 10 = m + 6 from by omega, show m + 16 - 12 = m + 4 from by omega, show m + 16 - 13 = m + 3 from by omega, show m + 16 - 15 = m + 1 from by omega, show m + 16 - 16 = m + 0 from by omega, mul_zero, add_zero, mul_one]
    simp only [a]
    ring
