import OMAStatements.S_mse_437554
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_437554.main := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, 0, by omega⟩
  · exact ⟨k - 3, 1, by omega⟩
