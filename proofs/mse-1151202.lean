import OMAStatements.S_mse_1151202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1151202.main := by
  intro S ⟨f, hf⟩
  exact Function.cantor_surjective f hf.2
