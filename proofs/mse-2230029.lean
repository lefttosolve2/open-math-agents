import OMAStatements.S_mse_2230029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2230029.main := by
  constructor
  intro e
  have h : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide
  have h4 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 := by decide
  apply h4
  exact e.symm.injective ((map_pow e.symm _ 2).trans ((h _).trans (map_one e.symm).symm))
