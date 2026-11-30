import OMAStatements.S_mo_265318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265318.main := by
  have h₁ : IntervalIntegrable (fun t : ℝ => -2 * t ^ 2) MeasureTheory.volume (2 / 3) 1 :=
    (by fun_prop : Continuous (fun t : ℝ => -2 * t ^ 2)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => 4 * t) MeasureTheory.volume (2 / 3) 1 :=
    (by fun_prop : Continuous (fun t : ℝ => 4 * t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (h₁.add h₂) (intervalIntegrable_const),
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_id,
    intervalIntegral.integral_const]
  norm_num
