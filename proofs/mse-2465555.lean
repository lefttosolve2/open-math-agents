import OMAStatements.S_mse_2465555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2465555.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n < 69 ∨ 69 ≤ n by omega) with h | h
    · interval_cases n
      · exact ⟨6, 2, rfl⟩
      · exact ⟨13, 0, rfl⟩
      · exact ⟨3, 3, rfl⟩
      · exact ⟨10, 1, rfl⟩
      · exact ⟨0, 4, rfl⟩
    · obtain ⟨a, b, hab⟩ := ih (n - 5) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩
