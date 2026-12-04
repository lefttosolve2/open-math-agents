import OMAStatements.S_mo_138630
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu1
  have h1 : u ≠ 0 := hu.ne'
  have h2 : 1 - u ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp; ring
