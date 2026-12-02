import OMAStatements.S_mo_337425
import Mathlib

open OMA.S_mo_337425 in
theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  refine ⟨?_, ?_⟩
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp [Real.sin_pi, Real.cos_pi] <;> ring
  · nlinarith [Real.pi_gt_three]
