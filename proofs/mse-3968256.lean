import OMAStatements.S_mse_3968256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3968256.main := by
  refine ⟨0, fun n => by omega, fun e h => ?_⟩
  have := h e
  omega
