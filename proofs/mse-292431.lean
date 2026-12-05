import OMAStatements.S_mse_292431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_292431.main := by
  intro A B _ _ _
  simp [Fintype.card_fun, Fintype.card_option]
