import OMAStatements.S_mse_907558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_907558.main := by
  intro T h2 h k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num [h2]
  | succ m hm ih => rw [h m hm, ih]; ring
