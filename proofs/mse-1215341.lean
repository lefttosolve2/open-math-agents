import OMAStatements.S_mse_1215341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1215341.main := by
  intro α β
  exact Function.Embedding.total α β
