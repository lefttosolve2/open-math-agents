import OMAStatements.S_mse_1020016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1020016.main := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 17
    · interval_cases n
      · exact ⟨2, 1, rfl⟩
      · exact ⟨5, 0, rfl⟩
      · exact ⟨0, 2, rfl⟩
    · obtain ⟨a, b, hab⟩ := ih (n - 3) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩
