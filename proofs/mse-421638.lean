import OMAStatements.S_mse_421638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_421638.main := by
  intro α β
  exact Function.Embedding.total α β
