import OMAStatements.S_mse_2760141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2760141.main := by
  intro C h1 h2 hrec
  have key : ∀ n : ℕ, 1 ≤ n → C n = 7 - 2 ^ n ∧ C (n + 1) = 7 - 2 ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨by rw [h1]; norm_num, by norm_num [h2]⟩
    | succ m hm ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + 1 = m + 2 by ring, hrec (m + 2) (by omega), show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, ih.1, ih.2]
      ring
  exact fun n hn => (key n hn).1
