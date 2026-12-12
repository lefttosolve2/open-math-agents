import OMAStatements.S_mse_389725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_389725.main := by
  intro x
  rcases abs_cases (x + 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases abs_cases (x - 3) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> constructor <;> intro h <;> linarith
