import OMAStatements.S_mse_486705
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_486705.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 9 ≤ k ^ 2 := by nlinarith
    nlinarith
