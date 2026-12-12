import OMAStatements.S_mse_4769278
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4769278.main := by
  intro x
  rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (1 + x) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
