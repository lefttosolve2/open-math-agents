import OMAStatements.S_mo_331213
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_331213.main := by
  intro p1 p2 u1 φ φ₁ hφ hp2
  nlinarith [mul_nonneg (mul_nonneg hφ hp2) (sq_nonneg u1)]
