import OMAStatements.S_mo_41573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41573.main := by
  intro U ho hd
  exact dense_iInter_of_isOpen_nat ho hd
