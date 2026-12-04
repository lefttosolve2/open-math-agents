import OMAStatements.S_mo_214996
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := by
  intro a b x
  rw [det_fin_three]
  simp
  ring
