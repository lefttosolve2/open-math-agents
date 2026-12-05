import OMAStatements.S_mse_2495561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2495561.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨4 * c + 2 - k, ?_⟩
    push_cast
    linear_combination 4 * hc
