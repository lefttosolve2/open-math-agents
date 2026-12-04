import OMAStatements.S_mo_350566
import Mathlib

-- Polynomial identity in k: both sides equal 4k^2 + 12k + 9.

theorem OMA.solution : type_of% @OMA.S_mo_350566.main := by
  intro k
  show (2 * k + 3) ^ 2 = 1 + (2 * k + 3) + (2 * k + 3 + 2) + k * (2 * k + 3) + k * (2 * k + 3 + 2)
  ring
