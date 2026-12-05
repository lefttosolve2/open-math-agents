import OMAStatements.S_mse_2049303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2049303.main := by
  intro p z z₀ h
  exact (p.continuous.tendsto z₀).comp h
