import OMAStatements.S_mse_249350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_249350.main := by
  constructor
  intro e
  have h : ∀ x : ZMod 4 × ZMod 2, 4 • x = 0 := by decide
  have h8 : (4 • (1 : ZMod 8)) ≠ 0 := by decide
  apply h8
  apply e.symm.injective
  rw [map_nsmul, map_zero]
  exact h _
