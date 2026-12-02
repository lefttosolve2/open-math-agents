import OMAStatements.S_mse_2981975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2981975.main := by
  intro x
  rcases abs_cases (x - 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases abs_cases (x + 1) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> linarith
