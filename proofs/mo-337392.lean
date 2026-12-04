import OMAStatements.S_mo_337392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337392.main := by
  exact fun L T => FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable
