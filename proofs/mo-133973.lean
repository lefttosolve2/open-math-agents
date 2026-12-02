import OMAStatements.S_mo_133973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133973.main := by
  intro G _ _ p _ P Q
  exact MulAction.exists_smul_eq G P Q
