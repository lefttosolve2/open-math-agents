import OMAStatements.S_mo_402600
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  exact jacobiSym.quadratic_reciprocity ha hb
