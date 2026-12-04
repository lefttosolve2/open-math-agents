import OMAStatements.S_mo_261176
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_261176.main := by
  intro f hf hm
  exact lintegral_iSup hf hm
