import OMAStatements.S_mse_2166563
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2166563.main := by
  rintro ⟨c, ⟨hc0, hc1⟩, h⟩
  have := h ((c + 1) / 2) ⟨by linarith, by linarith⟩
  linarith
