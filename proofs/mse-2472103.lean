import OMAStatements.S_mse_2472103
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2472103.main := by
  intro a h0 h1 hs
  have key : ∀ n, a n = 2 ^ (n + 1) + 3 * (-1) ^ n ∧ a (n + 1) = 2 ^ (n + 2) + 3 * (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num [h0, h1]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hs n, ih.1, ih.2]
      ring
  exact fun n => (key n).1
