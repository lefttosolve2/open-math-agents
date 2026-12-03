import OMAStatements.S_mse_946001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_946001.main := by
  intro f c L h
  exact (Real.continuous_sqrt.tendsto L).comp h
