import OMAStatements.S_mo_287656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287656.main := by
  intro α f
  exact Function.cantor_surjective f
