import OMAStatements.S_mse_665936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_665936.main := by
  intro α A
  exact ⟨Set.union_compl_self A, Set.inter_compl_self A⟩
