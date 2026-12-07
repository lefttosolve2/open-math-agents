import OMAStatements.S_mse_4507066
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4507066.main := by
  intro a b h1 h2
  rcases abs_cases a with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases abs_cases b with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rw [abs_le] <;> constructor <;> nlinarith
