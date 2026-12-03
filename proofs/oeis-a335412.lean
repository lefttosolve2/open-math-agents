import OMAStatements.S_oeis_a335412
import Mathlib

-- Problem: A335412 generating function.
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a335412

theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  have k3 : C (3 : ℤ) = (3 : ℤ⟦X⟧) := map_ofNat C 3
  have k6 : C (6 : ℤ) = (6 : ℤ⟦X⟧) := map_ofNat C 6
  have k9 : C (9 : ℤ) = (9 : ℤ⟦X⟧) := map_ofNat C 9
  have k18 : C (18 : ℤ) = (18 : ℤ⟦X⟧) := map_ofNat C 18
  have k24 : C (24 : ℤ) = (24 : ℤ⟦X⟧) := map_ofNat C 24
  have k30 : C (30 : ℤ) = (30 : ℤ⟦X⟧) := map_ofNat C 30
  have k33 : C (33 : ℤ) = (33 : ℤ⟦X⟧) := map_ofNat C 33
  have k42 : C (42 : ℤ) = (42 : ℤ⟦X⟧) := map_ofNat C 42
  have k75 : C (75 : ℤ) = (75 : ℤ⟦X⟧) := map_ofNat C 75
  have e1 : PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) =
      PowerSeries.mk a - PowerSeries.mk a * X ^ 1 - PowerSeries.mk a * X ^ 2 + PowerSeries.mk a * X ^ 3 - PowerSeries.mk a * X ^ 10 + PowerSeries.mk a * X ^ 11 + PowerSeries.mk a * X ^ 12 - PowerSeries.mk a * X ^ 13 := by
    ring
  have e2 : (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) =
      C (3 : ℤ) * (X ^ 1) + C (9 : ℤ) * (X ^ 2) + C (24 : ℤ) * (X ^ 3) + C (6 : ℤ) * (X ^ 4) + C (42 : ℤ) * (X ^ 5) + C (6 : ℤ) * (X ^ 6) + C (42 : ℤ) * (X ^ 7) + C (6 : ℤ) * (X ^ 8) + C (42 : ℤ) * (X ^ 9) - C (30 : ℤ) * (X ^ 10) + C (75 : ℤ) * (X ^ 11) + C (33 : ℤ) * (X ^ 12) - C (18 : ℤ) * (X ^ 13) := by
    rw [k3, k6, k9, k18, k24, k30, k33, k42, k75]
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
    have t4 : ¬ m + 14 = 4 := by omega
    have t5 : ¬ m + 14 = 5 := by omega
    have t6 : ¬ m + 14 = 6 := by omega
    have t7 : ¬ m + 14 = 7 := by omega
    have t8 : ¬ m + 14 = 8 := by omega
    have t9 : ¬ m + 14 = 9 := by omega
    have t10 : ¬ m + 14 = 10 := by omega
    have t11 : ¬ m + 14 = 11 := by omega
    have t12 : ¬ m + 14 = 12 := by omega
    have t13 : ¬ m + 14 = 13 := by omega
    simp only [s1, s2, s3, s10, s11, s12, s13, c1, c2, c3, c10, c11, c12, c13, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, if_true, if_false]
    rw [show a (m + 14) = a (m + 13) + a (m + 12) - a (m + 11) + a (m + 4) - a (m + 3) - a (m + 2) + a (m + 1) from rfl]
    ring
