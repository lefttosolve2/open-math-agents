import OMAStatements.S_mse_1105906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1105906.main := by
  intro n hn
  obtain ⟨k, hk⟩ := hn
  exact ⟨k - n - 1, by omega⟩
