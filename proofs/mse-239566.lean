import OMAStatements.S_mse_239566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_239566.main := by
  intro α A B hB h
  exact hB.subset h
