import OMAStatements.S_oeis_a356837
import Mathlib

open OMA.S_oeis_a356837
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a356837.main := by
  have hq : ∀ F : PowerSeries ℤ, F * ((X - 1) * (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1)) = (1 : ℤ) • (F * X ^ 0) + (-13 : ℤ) • (F * X ^ 1) + (11 : ℤ) • (F * X ^ 2) + (-29 : ℤ) • (F * X ^ 3) + (29 : ℤ) • (F * X ^ 4) + (-11 : ℤ) • (F * X ^ 5) + (13 : ℤ) • (F * X ^ 6) + (-1 : ℤ) • (F * X ^ 7) := by
    intro F; simp only [zsmul_eq_mul]; push_cast; ring
  have hr : ((X + 1) * (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) : PowerSeries ℤ) = (1 : ℤ) • X ^ 0 + (7 : ℤ) • X ^ 1 + (11 : ℤ) • X ^ 2 + (23 : ℤ) • X ^ 3 + (23 : ℤ) • X ^ 4 + (11 : ℤ) • X ^ 5 + (7 : ℤ) • X ^ 6 + (1 : ℤ) • X ^ 7 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_zsmul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk, smul_eq_mul]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show 0 ≤ m + 8 from by omega, show 1 ≤ m + 8 from by omega, show 2 ≤ m + 8 from by omega, show 3 ≤ m + 8 from by omega, show 4 ≤ m + 8 from by omega, show 5 ≤ m + 8 from by omega, show 6 ≤ m + 8 from by omega, show 7 ≤ m + 8 from by omega, if_true, show m + 8 ≠ 0 from by omega, show m + 8 ≠ 1 from by omega, show m + 8 ≠ 2 from by omega, show m + 8 ≠ 3 from by omega, show m + 8 ≠ 4 from by omega, show m + 8 ≠ 5 from by omega, show m + 8 ≠ 6 from by omega, show m + 8 ≠ 7 from by omega, if_false, Nat.sub_zero, show m + 8 - 1 = m + 7 from by omega, show m + 8 - 2 = m + 6 from by omega, show m + 8 - 3 = m + 5 from by omega, show m + 8 - 4 = m + 4 from by omega, show m + 8 - 5 = m + 3 from by omega, show m + 8 - 6 = m + 2 from by omega, show m + 8 - 7 = m + 1 from by omega, mul_zero, add_zero, mul_one]
    simp only [a]
    ring
