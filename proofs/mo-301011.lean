import OMAStatements.S_mo_301011
import Mathlib

/-! Lagrange's four-square theorem, from Mathlib's `Nat.sum_four_squares`. -/

theorem OMA.solution : type_of% @OMA.S_mo_301011.main := by
  intro n
  exact Nat.sum_four_squares n
