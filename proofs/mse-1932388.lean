import OMAStatements.S_mse_1932388
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1932388.main := by
  intro a h0 h1 hrec
  have key : ∀ n : ℕ, a n = Nat.factorial (n + 1) ∧ a (n + 1) = Nat.factorial (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [h0]; rfl, by show a 1 = Nat.factorial 2; rw [h1]; rfl⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show a (n + 2) = Nat.factorial (n + 3)
      rw [hrec n, ih.1, ih.2]
      simp only [Nat.factorial_succ]
      ring
  exact fun n => (key n).1
