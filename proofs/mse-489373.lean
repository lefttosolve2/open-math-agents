import OMAStatements.S_mse_489373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_489373.main := by
  intro f h1 h n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [h1]
  | succ m hm ih => rw [h (m + 1) (by omega), Nat.add_sub_cancel, ih]; ring
