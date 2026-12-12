import OMAStatements.S_mse_2074730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2074730.main := by
  intro n m h
  obtain ⟨f, hf⟩ := h
  simpa using Fintype.card_le_of_injective f hf
