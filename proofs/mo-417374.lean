import OMAStatements.S_mo_417374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417374.main := by
  intro a b c ha hb h
  exact not_fermat_42 ha hb h
