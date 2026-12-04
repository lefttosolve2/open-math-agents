import OMAStatements.S_mo_337425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi]
    ring
  · have h := Real.pi_gt_three
    nlinarith
