import OMAStatements.S_mse_2534587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2534587.main := by
  intro a h1 h2 h3 hrec
  have key : ∀ n : ℕ, 1 ≤ n → a n = n ^ 2 ∧ a (n + 1) = (n + 1) ^ 2 ∧ a (n + 2) = (n + 2) ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨by norm_num [h1], by norm_num [h2], by norm_num [h3]⟩
    | succ m hm ih =>
      obtain ⟨e0, e1, e2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · push_cast; linear_combination e1
      · rw [show m + 1 + 1 = m + 2 by ring]; push_cast; linear_combination e2
      · rw [show m + 1 + 2 = m + 3 by ring, hrec (m + 3) (by omega), show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, e0, e1, e2]
        push_cast
        ring
  exact fun n hn => (key n hn).1
