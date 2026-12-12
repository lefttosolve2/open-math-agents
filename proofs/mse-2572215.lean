import OMAStatements.S_mse_2572215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2572215.main := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
