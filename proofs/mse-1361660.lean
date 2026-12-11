import OMAStatements.S_mse_1361660
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1361660.main := by
  intro a h1 h2 hrec
  have key : ∀ n : ℕ, 1 ≤ n → a n = Nat.factorial (n + 1) ∧ a (n + 1) = Nat.factorial (n + 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨by rw [h1]; rfl, by show a 2 = Nat.factorial 3; rw [h2]; rfl⟩
    | succ m hm ih =>
      refine ⟨ih.2, ?_⟩
      show a (m + 2) = Nat.factorial (m + 3)
      rw [hrec (m + 2) (by omega), show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, ih.1, ih.2]
      simp only [Nat.factorial_succ]
      ring
  exact fun n hn => (key n hn).1
