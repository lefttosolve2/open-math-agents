import OMAStatements.S_mse_374841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_374841.main := by
  rintro ⟨x, hx⟩
  have := Real.sqrt_nonneg x
  linarith
