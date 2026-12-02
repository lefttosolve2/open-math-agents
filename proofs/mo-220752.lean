import OMAStatements.S_mo_220752
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220752.main := by
  intro X _ _ U h1 h2
  exact dense_iInter_of_isOpen h1 h2
