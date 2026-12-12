import OMAStatements.S_mse_4299840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4299840.main := by
  intro x hx
  have hpos : 0 < |x + 5| := abs_pos.2 (fun h => hx (by linarith))
  rw [abs_div, div_le_iff₀ hpos]
  rcases abs_cases (x - 4) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (x + 5) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> constructor <;> intro h <;> (try rcases h with h | h) <;> first | linarith | (left; linarith) | (right; linarith)
