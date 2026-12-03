import OMAStatements.S_mse_1449317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1449317.main := by
  intro a L h
  first
    | exact h.abs
    | exact (continuous_abs.tendsto L).comp h
