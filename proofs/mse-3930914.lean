import OMAStatements.S_mse_3930914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3930914.main := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨3 * k + 4 ^ (2 * n + 1), by linear_combination 3 * hk⟩
