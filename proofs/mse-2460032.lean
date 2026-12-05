import OMAStatements.S_mse_2460032
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2460032.main := by
  intro G _ N _ a
  exact Subgroup.pow_index_mem N a
