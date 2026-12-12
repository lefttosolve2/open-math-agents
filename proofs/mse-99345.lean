import OMAStatements.S_mse_99345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_99345.main := by
  intro u x h
  exact (Real.continuous_sqrt.tendsto x).comp h
