import OMAStatements.S_mo_194855
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_194855.main := by
  intro r x
  revert r x
  decide
