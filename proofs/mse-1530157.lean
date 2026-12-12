import OMAStatements.S_mse_1530157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1530157.main := by
  intro a h0 h1 hr
  have key : ∀ n : ℕ, a n = (-1) ^ n * ((n : ℤ) + 1) ∧ a (n + 1) = (-1) ^ (n + 1) * (((n + 1 : ℕ) : ℤ) + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [h0], by norm_num [h1]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hr, ih.1, ih.2]
      push_cast
      ring
  exact fun n => (key n).1
