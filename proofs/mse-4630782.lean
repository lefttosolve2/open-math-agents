import OMAStatements.S_mse_4630782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4630782.main := by
  intro x₀ h
  simpa [one_div] using tendsto_inv₀ h
