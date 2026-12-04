import OMAStatements.S_mo_337425
import Mathlib

open OMA.S_mo_337425


theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, mul_zero]
    ring
  · nlinarith [Real.pi_gt_three]
