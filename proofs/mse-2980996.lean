import OMAStatements.S_mse_2980996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2980996.main := by
  intro n
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨10 * m + 3, by rw [pow_succ, hm]; ring1⟩
