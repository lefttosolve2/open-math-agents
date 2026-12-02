import OMAStatements.S_mse_4430240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4430240.main := by
  have key : ∀ n : ℕ, 18 ≤ n → ∃ a b c : ℕ, 4 * a + 7 * b + 11 * c = n := by
    intro n hn
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h
    · exact ⟨n / 4, 0, 0, by omega⟩
    · exact ⟨(n - 21) / 4, 3, 0, by omega⟩
    · exact ⟨(n - 18) / 4, 1, 1, by omega⟩
    · exact ⟨(n - 11) / 4, 0, 1, by omega⟩
  constructor
  · rintro ⟨a, b, c, h⟩
    omega
  · intro n hn
    by_contra hlt
    push_neg at hlt
    exact hn (key n (by omega))
