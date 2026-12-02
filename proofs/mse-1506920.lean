import OMAStatements.S_mse_1506920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1506920.main := by
  intro K V _ _ _ _ s t
  exact Submodule.finrank_sup_add_finrank_inf_eq s t
