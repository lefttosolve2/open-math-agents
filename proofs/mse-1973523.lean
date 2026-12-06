import OMAStatements.S_mse_1973523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1973523.main := by
  intro a h0 h1 hr
  have key : ∀ n, a n = (-3) ^ n ∧ a (n + 1) = (-3) ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by norm_num [h0], by norm_num [h1]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 by ring, hr, ih.1, ih.2]
      ring
  intro n
  exact (key n).1
