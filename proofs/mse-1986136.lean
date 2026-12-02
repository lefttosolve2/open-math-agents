import OMAStatements.S_mse_1986136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1986136.main := by
  intro α n U
  exact Set.compl_iInter U
