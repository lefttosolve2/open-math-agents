import OMAStatements.S_mse_4284287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4284287.main := by
  intro a b
  rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases b with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases abs_cases (a + b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases (a - b) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
