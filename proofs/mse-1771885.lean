import OMAStatements.S_mse_1771885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1771885.main := by
  intro α A B hB h
  exact hB.subset h
