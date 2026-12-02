import OMAStatements.S_mo_146434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146434.main := by
  intro x y hx hy
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_nonneg (x - y)]
