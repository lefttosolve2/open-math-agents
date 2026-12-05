import OMAStatements.S_mse_2400526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2400526.main := by
  intro f h0 h1 hr
  have key : ∀ n, f n = 2 * 3 ^ n + (-2) ^ (n + 1) ∧ f (n + 1) = 2 * 3 ^ (n + 1) + (-2) ^ (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨by norm_num [h0], by norm_num [h1]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := hr n
      rw [show n + 1 + 1 = n + 2 from rfl, e, ih.1, ih.2]
      ring
  intro n
  exact (key n).1
