import OMAStatements.S_mse_480893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_480893.main := by
  intro x y h
  exact mul_eq_zero.mp h
