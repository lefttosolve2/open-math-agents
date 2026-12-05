import OMAStatements.S_mse_3105685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3105685.main := by
  intro n _
  have h : (((2 * n).choose 2 : ℕ) : ℚ) = ((2 * n.choose 2 + n ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  exact_mod_cast h
