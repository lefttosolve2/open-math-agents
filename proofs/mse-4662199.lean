import OMAStatements.S_mse_4662199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4662199.main := by
  intro x y z w hxy hzw
  rcases abs_cases (x - w) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (y - z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (x - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases (y - w) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    linarith
