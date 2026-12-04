import OMAStatements.S_mse_659020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_659020.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨7 * m + 2 * 3 ^ k, by rw [pow_succ, pow_succ]; linear_combination 7 * hm⟩
