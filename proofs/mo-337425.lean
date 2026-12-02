import OMAStatements.S_mo_337425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  have hpi := Real.pi_gt_three
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
    ring
  · nlinarith
