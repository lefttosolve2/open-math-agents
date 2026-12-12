import OMAStatements.S_mse_3956176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3956176.main := by
  intro α β A C B D hA hB
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨⟨hx, hB hy⟩, ⟨hA hx, hy⟩⟩
  · rintro ⟨⟨hx, _⟩, ⟨_, hy⟩⟩
    exact ⟨hx, hy⟩
