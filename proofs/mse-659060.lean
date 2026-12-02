import OMAStatements.S_mse_659060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_659060.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega
