import OMAStatements.S_mse_334897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_334897.main := by
  intro x y
  rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.sin_two_mul]
  ring
