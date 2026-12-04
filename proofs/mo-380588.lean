import OMAStatements.S_mo_380588
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [det_mul, det_conjTranspose]
