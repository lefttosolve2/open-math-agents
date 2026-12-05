import OMAStatements.S_mse_3461091
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3461091.main := by
  intro a h0 h1 hr
  have key : ∀ n : ℕ, a n = 2 ^ (n + 1) - n ∧ a (n + 1) = 2 ^ (n + 2) - (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      refine ⟨by rw [ih.2] <;> push_cast <;> ring, ?_⟩
      rw [hr (k + 1 + 1) (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
        show k + 1 + 1 - 2 = k by omega, ih.1, ih.2]
      push_cast
      ring
  intro n
  exact (key n).1
