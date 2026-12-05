import OMAStatements.S_mse_1213399
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1213399.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 5 ^ (2 * k) + k - 1, ?_⟩
    push_cast
    linear_combination hc
