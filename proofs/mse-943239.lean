import OMAStatements.S_mse_943239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_943239.main := by
  intro m P h n hn
  induction n, hn using Nat.le_induction with
  | base => exact pow_one P
  | succ k hk ih =>
    rw [pow_succ, ih]
    exact h
