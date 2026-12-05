import OMAStatements.S_mse_2422666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2422666.main := by
  intro s h0 h1 hrec
  have key : ∀ n : ℕ, s n = 5 ^ n - 1 ∧ s (n + 1) = 5 ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero => exact ⟨by rw [h0]; norm_num, by norm_num [h1]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, hrec (n + 2) (by omega), show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, ih.1, ih.2]
      ring
  exact fun n => (key n).1
