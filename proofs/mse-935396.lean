import OMAStatements.S_mse_935396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_935396.main := by
  intro x h0 h1 hr
  have key : ∀ n : ℕ, x n = 2 ^ (n + 2) - 3 ∧ x (n + 1) = 2 ^ (n + 3) - 3 := by
    intro n
    induction n with
    | zero => rw [h0, h1]; norm_num
    | succ k ih =>
      refine ⟨by rw [ih.2], ?_⟩
      rw [hr (k + 1 + 1) (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
        show k + 1 + 1 - 2 = k by omega, ih.1, ih.2]
      ring
  intro n
  exact (key n).1
