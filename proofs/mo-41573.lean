import OMAStatements.S_mo_41573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41573.main := by
  exact fun U h1 h2 => dense_iInter_of_isOpen h1 h2
