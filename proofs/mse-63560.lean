import OMAStatements.S_mse_63560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_63560.main := by
  intro d h4 hr n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h4]; norm_num
  | succ k hk ih =>
    rw [hr k hk, ih]
    push_cast
    ring
