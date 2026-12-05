import OMAStatements.S_mo_435891
import Mathlib.Tactic.Ring

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  refine ⟨?_, ?_⟩
  · ext n
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      ring
  · ext n
    cases n with
    | zero =>
      simp [mul_assoc]
    | succ n =>
      have h1 : (2 * X * rescale (4 : ℚ) (PowerSeries.mk fun k => (2 : ℚ) ^ (k ^ 2))) =
          C (2 : ℚ) * (X * rescale (4 : ℚ) (PowerSeries.mk fun k => (2 : ℚ) ^ (k ^ 2))) := by
        rw [show (2 : PowerSeries ℚ) = C 2 from rfl, mul_assoc]
      rw [h1, coeff_C_mul, coeff_succ_X_mul, coeff_rescale, coeff_mk, map_sub, coeff_mk, coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4, ← pow_add, ← pow_succ']
      congr 1
      ring
