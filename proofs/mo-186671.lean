import OMAStatements.S_mo_186671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186671.main := by
  exact (algebraicClosure.isAlgClosure ℚ ℂ).1
