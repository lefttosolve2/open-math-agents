import OMAStatements.S_mo_250671
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  push_cast
  generalize (a : ZMod 4) = x
  generalize (b : ZMod 4) = y
  generalize (c : ZMod 4) = z
  revert x y z; decide
