import OMAStatements.S_oeis_a322048
import Mathlib
open PowerSeries OMA.S_oeis_a322048 in
theorem OMA.solution : type_of% @OMA.S_oeis_a322048.main := by
  have h : ((1 - X) * (1 - 2 * X) : PowerSeries ℤ) = 1 - C 3 * X + C 2 * X ^ 2 := by
    simp only [map_ofNat]; ring
  have r : (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ)
      = C 1 * X + C 2 * X^2 + C 2 * X^3 + C 6 * X^5 := by
    simp only [map_ofNat, map_one]; ring
  have e2 : ∀ k, coeff k (2:PowerSeries ℤ) = if k = 0 then 2 else 0 := by
    intro k
    rw [show (2:PowerSeries ℤ) = C 2 from by simp]
    rw [coeff_C]
  have e2' : constantCoeff (2:PowerSeries ℤ) = 2 := by
    rw [← coeff_zero_eq_constantCoeff_apply, e2]; simp
  have e6 : ∀ k, coeff k (6:PowerSeries ℤ) = if k = 0 then 6 else 0 := by
    intro k
    rw [show (6:PowerSeries ℤ) = C 6 from by simp]
    rw [coeff_C]
  have e6' : constantCoeff (6:PowerSeries ℤ) = 6 := by
    rw [← coeff_zero_eq_constantCoeff_apply, e6]; simp
  have e3 : ∀ k, coeff k (3:PowerSeries ℤ) = if k = 0 then 3 else 0 := by
    intro k
    rw [show (3:PowerSeries ℤ) = C 3 from by simp]
    rw [coeff_C]
  have e3' : constantCoeff (3:PowerSeries ℤ) = 3 := by
    rw [← coeff_zero_eq_constantCoeff_apply, e3]; simp
  rw [h, r]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, mul_left_comm _ (C _), coeff_C_mul, coeff_mk,
    coeff_mul_X_pow', coeff_X_pow, coeff_X]
  rcases n with _|_|_|_|_|_|n
  · simp [a, -map_ofNat, coeff_C, e2, e2', e6, e6', e3, e3']
  · simp [a, -map_ofNat, coeff_C, e2, e2', e6, e6', e3, e3']
  · simp [a, -map_ofNat, coeff_C, e2, e2', e6, e6', e3, e3']
  · simp [a, -map_ofNat, coeff_C, e2, e2', e6, e6', e3, e3']
  · simp [a, -map_ofNat, coeff_C, e2, e2', e6, e6', e3, e3']
  · simp [a, -map_ofNat, coeff_C, e2, e2', e6, e6', e3, e3']
  · have h1 : a (n+6) = 2 * a (n+5) + 11 := rfl
    have h2 : a (n+5) = 2 * a (n+4) + 11 := rfl
    simp (config := {failIfUnchanged := false}) [Nat.succ_sub_succ, e2, e2', e6, e6', e3, e3']
    rw [h1, h2]
    ring
