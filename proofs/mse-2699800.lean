import OMAStatements.S_mse_2699800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2699800.main := by
  intro h
  have h1 := h 1 1 (fun n _ => by norm_num)
  rcases h1 with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;> norm_num at h2
