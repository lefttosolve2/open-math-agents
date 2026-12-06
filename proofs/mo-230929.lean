import OMAStatements.S_mo_230929
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R _ f
  simp [derivative_add, derivative_mul, derivative_X, sq]
  ring
