import OMAStatements.S_mse_2215775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2215775.main := by
  intro x y
  simp only [Int.ModEq]
  omega
