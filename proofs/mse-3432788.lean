import OMAStatements.S_mse_3432788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3432788.main := by
  intro α A B s hs x hx
  exact ⟨hs.1 hx, hs.2 hx⟩
