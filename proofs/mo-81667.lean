import OMAStatements.S_mo_81667
import Mathlib

-- Lagrange's four-square theorem: Nat.sum_four_squares.

theorem OMA.solution : type_of% @OMA.S_mo_81667.main := by
  intro n
  exact Nat.sum_four_squares n
