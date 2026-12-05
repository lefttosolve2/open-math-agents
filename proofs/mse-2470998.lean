import OMAStatements.S_mse_2470998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2470998.main := by
  intro k hk
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, 0, by omega⟩
  · exact ⟨r - 2, 1, by omega⟩
