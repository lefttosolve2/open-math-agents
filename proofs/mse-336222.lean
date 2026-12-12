import OMAStatements.S_mse_336222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_336222.main := by
  intro α P h
  exact not_forall.mp h
