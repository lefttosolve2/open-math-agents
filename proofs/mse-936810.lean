import OMAStatements.S_mse_936810
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_936810.main := by
  intro n
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith
