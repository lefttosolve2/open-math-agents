import OMAStatements.S_mo_301738
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  exact intermediate_value_Icc hab hf ⟨ha, hb⟩
