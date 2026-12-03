import OMAStatements.S_oeis_a182097
import Mathlib

-- Problem: A182097: Expansion of 1/(1-x^2-x^3).
-- Upstream: formal-conjectures statements/oeis-a182097.lean:0 (declaration OMA.S_oeis_a182097.main)
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a182097

theorem OMA.solution : type_of% @OMA.S_oeis_a182097.main := by
  have e1 : PowerSeries.mk d * (1 - (X : PowerSeries ℤ) ^ 2 - X ^ 3) =
      PowerSeries.mk d - PowerSeries.mk d * X ^ 2 - PowerSeries.mk d * X ^ 3 := by
    ring
  rw [e1]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_one, coeff_mk]
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | (m + 3) =>
    have s2 : m + 3 - 2 = m + 1 := by omega
    have s3 : m + 3 - 3 = m := by omega
    have c2 : (2 : ℕ) ≤ m + 3 := by omega
    have c3 : (3 : ℕ) ≤ m + 3 := by omega
    have z : ¬ m + 3 = 0 := by omega
    simp only [s2, s3, c2, c3, if_true, z, if_false]
    rw [show d (m + 3) = d (m + 1) + d m from rfl]
    ring
