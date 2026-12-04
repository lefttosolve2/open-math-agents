import OMAStatements.S_mse_4548363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4548363.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 49
    · interval_cases n
      · exact ⟨4, 0, 1, rfl⟩
      · exact ⟨0, 5, 0, rfl⟩
      · exact ⟨1, 0, 2, rfl⟩
      · exact ⟨0, 3, 1, rfl⟩
      · exact ⟨8, 0, 0, rfl⟩
      · exact ⟨0, 1, 2, rfl⟩
    · obtain ⟨x, y, z, hxyz⟩ := ih (n - 6) (by omega) (by omega)
      exact ⟨x + 1, y, z, by omega⟩
