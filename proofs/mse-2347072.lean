import OMAStatements.S_mse_2347072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2347072.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a - b, 2 * b, by ring⟩
  · rintro ⟨x, y, rfl⟩
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨y + k, k, by subst hk; ring⟩
    · rcases Int.even_or_odd y with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨x + m, m, by subst hm; ring⟩
      · exact ⟨x - (k + m + 1), k + m + 1, by subst hk; subst hm; ring⟩
