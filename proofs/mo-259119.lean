import OMAStatements.S_mo_259119
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y S
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    have h : (n:ℝ) * (x + 2 * Real.pi) = (n:ℝ) * x + n * (2 * Real.pi) := by ring
    rw [h, Real.cos_add_int_mul_two_pi]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_neg, Real.cos_neg]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    have h : (m:ℝ) * (y + 2 * Real.pi) = (m:ℝ) * y + m * (2 * Real.pi) := by ring
    rw [h, Real.cos_add_int_mul_two_pi]
  · refine tsum_congr fun n => tsum_congr fun m => ?_
    rw [mul_neg, Real.cos_neg]
