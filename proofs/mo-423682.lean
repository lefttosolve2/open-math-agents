import OMAStatements.S_mo_423682
import Mathlib

/-! Cauchy–Schwarz for finite sums (Mathlib's `Finset.sum_mul_sq_le_sq_mul_sq`). -/

theorem OMA.solution : type_of% @OMA.S_mo_423682.main := by
  intro n f g
  exact Finset.sum_mul_sq_le_sq_mul_sq _ f g
