import OMAStatements.S_mse_2882114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2882114.main := by
  intro α β ha hb n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have e1 : k + 3 - 3 = k := by omega
  have e2 : k + 3 - 2 = k + 1 := by omega
  rw [e1, e2]
  linear_combination (α ^ k * (α - 1)) * ha + (β ^ k * (β - 1)) * hb
