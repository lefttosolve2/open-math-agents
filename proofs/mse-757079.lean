import OMAStatements.S_mse_757079
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_757079.main := by
  intro f hf hb
  exact ⟨⨆ x, f x, tendsto_atTop_ciSup hf hb⟩
