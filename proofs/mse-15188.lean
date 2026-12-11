import OMAStatements.S_mse_15188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_15188.main := by
  intro α A B C h1 h2 h3
  exact Set.Subset.antisymm h2 (h3.trans h1)
