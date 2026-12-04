import OMAStatements.S_mo_457936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_457936.main := by
  exact fun n => DyckWord.card_dyckWord_semilength_eq_catalan n
