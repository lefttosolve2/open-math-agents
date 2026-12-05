import OMAStatements.S_mse_1034343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1034343.main := by
  intro E _ _ W
  exact Submodule.inf_orthogonal_eq_bot W
