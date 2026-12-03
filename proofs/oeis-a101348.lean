import OMAStatements.S_oeis_a101348
import Mathlib

-- Problem: A101348 generating function.
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a101348

theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  have e1 : PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2) =
      PowerSeries.mk a - PowerSeries.mk a * X ^ 1 - PowerSeries.mk a * X ^ 3 + PowerSeries.mk a * X ^ 4 + PowerSeries.mk a * X ^ 6 + PowerSeries.mk a * X ^ 6 - PowerSeries.mk a * X ^ 7 - PowerSeries.mk a * X ^ 7 - PowerSeries.mk a * X ^ 9 - PowerSeries.mk a * X ^ 9 + PowerSeries.mk a * X ^ 10 + PowerSeries.mk a * X ^ 10 + PowerSeries.mk a * X ^ 12 - PowerSeries.mk a * X ^ 13 - PowerSeries.mk a * X ^ 15 + PowerSeries.mk a * X ^ 16 := by
    ring
  have e2 : (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) : PowerSeries ℤ) =
      X ^ 1 + X ^ 3 - X ^ 4 - X ^ 5 - X ^ 5 + X ^ 6 + X ^ 6 - X ^ 7 + X ^ 8 + X ^ 8 - X ^ 9 + X ^ 10 := by
    ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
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
  | 14 => norm_num [a]
  | 15 => norm_num [a]
  | (m + 16) =>
    have s1 : m + 16 - 1 = m + 15 := by omega
    have c1 : (1 : ℕ) ≤ m + 16 := by omega
    have s3 : m + 16 - 3 = m + 13 := by omega
    have c3 : (3 : ℕ) ≤ m + 16 := by omega
    have s4 : m + 16 - 4 = m + 12 := by omega
    have c4 : (4 : ℕ) ≤ m + 16 := by omega
    have s6 : m + 16 - 6 = m + 10 := by omega
    have c6 : (6 : ℕ) ≤ m + 16 := by omega
    have s7 : m + 16 - 7 = m + 9 := by omega
    have c7 : (7 : ℕ) ≤ m + 16 := by omega
    have s9 : m + 16 - 9 = m + 7 := by omega
    have c9 : (9 : ℕ) ≤ m + 16 := by omega
    have s10 : m + 16 - 10 = m + 6 := by omega
    have c10 : (10 : ℕ) ≤ m + 16 := by omega
    have s12 : m + 16 - 12 = m + 4 := by omega
    have c12 : (12 : ℕ) ≤ m + 16 := by omega
    have s13 : m + 16 - 13 = m + 3 := by omega
    have c13 : (13 : ℕ) ≤ m + 16 := by omega
    have s15 : m + 16 - 15 = m + 1 := by omega
    have c15 : (15 : ℕ) ≤ m + 16 := by omega
    have s16 : m + 16 - 16 = m + 0 := by omega
    have c16 : (16 : ℕ) ≤ m + 16 := by omega
    have t1 : ¬ m + 16 = 1 := by omega
    have t3 : ¬ m + 16 = 3 := by omega
    have t4 : ¬ m + 16 = 4 := by omega
    have t5 : ¬ m + 16 = 5 := by omega
    have t6 : ¬ m + 16 = 6 := by omega
    have t7 : ¬ m + 16 = 7 := by omega
    have t8 : ¬ m + 16 = 8 := by omega
    have t9 : ¬ m + 16 = 9 := by omega
    have t10 : ¬ m + 16 = 10 := by omega
    simp only [s1, s3, s4, s6, s7, s9, s10, s12, s13, s15, s16, c1, c3, c4, c6, c7, c9, c10, c12, c13, c15, c16, t1, t3, t4, t5, t6, t7, t8, t9, t10, if_true, if_false]
    rw [show a (m + 16) = a (m + 15) + a (m + 13) - a (m + 12) - 2 * a (m + 10) + 2 * a (m + 9) + 2 * a (m + 7) - 2 * a (m + 6) - a (m + 4) + a (m + 3) + a (m + 1) - a (m + 0) from rfl]
    ring
