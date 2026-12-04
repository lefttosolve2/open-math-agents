import OMAStatements.S_mo_323072
import Mathlib

-- Minkowski's lower bound for the discriminant: NumberField.abs_discr_ge.

theorem OMA.solution : type_of% @OMA.S_mo_323072.main := by
  intro K _ _ h
  exact NumberField.abs_discr_ge h
