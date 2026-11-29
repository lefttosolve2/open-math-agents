import OMAStatements.S_mo_265318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265318.main := by
  have i1 : IntervalIntegrable (fun t : ℝ => -2 * t ^ 2 + 4 * t) MeasureTheory.volume (2 / 3) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => (4 / 3 : ℝ)) MeasureTheory.volume (2 / 3) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun t : ℝ => -2 * t ^ 2) MeasureTheory.volume (2 / 3) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i4 : IntervalIntegrable (fun t : ℝ => 4 * t) MeasureTheory.volume (2 / 3) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_add i3 i4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num
