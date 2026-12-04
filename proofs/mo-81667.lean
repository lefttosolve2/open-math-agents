import OMAStatements.S_mo_81667

-- Credit: @joe-salamy-2
-- Lagrange's four-square theorem (Mathlib: Nat.sum_four_squares).

theorem OMA.solution : type_of% @OMA.S_mo_81667.main := by
  intro n
  exact Nat.sum_four_squares n
