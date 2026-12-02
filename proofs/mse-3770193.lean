import OMAStatements.S_mse_3770193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3770193.main := by
  intro n U hU hne
  exact (hU.measure_pos MeasureTheory.volume hne).ne'
