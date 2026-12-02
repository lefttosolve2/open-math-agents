import OMAStatements.S_mse_1493533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1493533.main := by
  intro α A B
  exact Set.sInter_pair A B
