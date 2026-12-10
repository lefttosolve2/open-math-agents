import OMAStatements.S_mo_331213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331213.main := by
  intro p₁ p₂ u₁ φ φ₁ hφ hp
  nlinarith [mul_nonneg (mul_nonneg hφ hp) (sq_nonneg u₁)]
