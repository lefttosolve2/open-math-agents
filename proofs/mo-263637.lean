import OMAStatements.S_mo_263637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263637.main := by
  intro X _ _ U hU hD
  exact dense_iInter_of_isOpen_nat hU hD
