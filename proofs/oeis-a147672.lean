import OMAStatements.S_oeis_a147672

open OMA.S_oeis_a147672

theorem OMA.solution : type_of% @OMA.S_oeis_a147672.main := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega]
  rw [a]