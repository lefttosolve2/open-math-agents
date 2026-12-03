import OMAStatements.S_oeis_a335411
import Mathlib

-- Problem: A335411 generating function.
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a335411

theorem OMA.solution : type_of% @OMA.S_oeis_a335411.main := by
  have k3 : C (3 : ℤ) = (3 : ℤ⟦X⟧) := map_ofNat C 3
  have k4 : C (4 : ℤ) = (4 : ℤ⟦X⟧) := map_ofNat C 4
  have k11 : C (11 : ℤ) = (11 : ℤ⟦X⟧) := map_ofNat C 11
  have k20 : C (20 : ℤ) = (20 : ℤ⟦X⟧) := map_ofNat C 20
  have k24 : C (24 : ℤ) = (24 : ℤ⟦X⟧) := map_ofNat C 24
  have k45 : C (45 : ℤ) = (45 : ℤ⟦X⟧) := map_ofNat C 45
  have e1 : PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      PowerSeries.mk a - PowerSeries.mk a * X ^ 1 - PowerSeries.mk a * X ^ 2 + PowerSeries.mk a * X ^ 3 - PowerSeries.mk a * X ^ 10 + PowerSeries.mk a * X ^ 11 + PowerSeries.mk a * X ^ 12 - PowerSeries.mk a * X ^ 13 := by
    ring
  have e2 : (X * (3 + 4 * X + 11 * X ^ 2 + 24 * X ^ 4 + 24 * X ^ 6 + 24 * X ^ 8 - 24 * X ^ 9 + 45 * X ^ 10 + 20 * X ^ 11 - 11 * X ^ 12) : PowerSeries ℤ) =
      C (3 : ℤ) * (X ^ 1) + C (4 : ℤ) * (X ^ 2) + C (11 : ℤ) * (X ^ 3) + C (24 : ℤ) * (X ^ 5) + C (24 : ℤ) * (X ^ 7) + C (24 : ℤ) * (X ^ 9) - C (24 : ℤ) * (X ^ 10) + C (45 : ℤ) * (X ^ 11) + C (20 : ℤ) * (X ^ 12) - C (11 : ℤ) * (X ^ 13) := by
    rw [k3, k4, k11, k20, k24, k45]
    ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub]
  simp only [coeff_C_mul_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk]
  match n with
  | 0 => norm_num [a]
  | 1 => norm_num [a]
  | 2 => norm_num [a]
  | 3 => norm_num [a]
  | 4 => norm_num [a]
  | 5 => norm_num [a]
  | 6 => norm_num [a]
  | 7 => norm_num [a]
  | 8 => norm_num [a]
  | 9 => norm_num [a]
  | 10 => norm_num [a]
  | 11 => norm_num [a]
  | 12 => norm_num [a]
  | 13 => norm_num [a]
  | (m + 14) =>
    have s1 : m + 14 - 1 = m + 13 := by omega
    have c1 : (1 : ℕ) ≤ m + 14 := by omega
    have s2 : m + 14 - 2 = m + 12 := by omega
    have c2 : (2 : ℕ) ≤ m + 14 := by omega
    have s3 : m + 14 - 3 = m + 11 := by omega
    have c3 : (3 : ℕ) ≤ m + 14 := by omega
    have s10 : m + 14 - 10 = m + 4 := by omega
    have c10 : (10 : ℕ) ≤ m + 14 := by omega
    have s11 : m + 14 - 11 = m + 3 := by omega
    have c11 : (11 : ℕ) ≤ m + 14 := by omega
    have s12 : m + 14 - 12 = m + 2 := by omega
    have c12 : (12 : ℕ) ≤ m + 14 := by omega
    have s13 : m + 14 - 13 = m + 1 := by omega
    have c13 : (13 : ℕ) ≤ m + 14 := by omega
    have t1 : ¬ m + 14 = 1 := by omega
    have t2 : ¬ m + 14 = 2 := by omega
    have t3 : ¬ m + 14 = 3 := by omega
    have t5 : ¬ m + 14 = 5 := by omega
    have t7 : ¬ m + 14 = 7 := by omega
    have t9 : ¬ m + 14 = 9 := by omega
    have t10 : ¬ m + 14 = 10 := by omega
    have t11 : ¬ m + 14 = 11 := by omega
    have t12 : ¬ m + 14 = 12 := by omega
    have t13 : ¬ m + 14 = 13 := by omega
    simp only [s1, s2, s3, s10, s11, s12, s13, c1, c2, c3, c10, c11, c12, c13, t1, t2, t3, t5, t7, t9, t10, t11, t12, t13, if_true, if_false]
    rw [show a (m + 14) = a (m + 13) + a (m + 12) - a (m + 11) + a (m + 4) - a (m + 3) - a (m + 2) + a (m + 1) from rfl]
    ring
