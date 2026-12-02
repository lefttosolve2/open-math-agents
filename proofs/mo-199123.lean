import OMAStatements.S_mo_199123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199123.main := by
  intro V _ G
  exact SimpleGraph.connected_or_connected_compl G
