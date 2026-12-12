import OMAStatements.S_mse_2003673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2003673.main := by
  intro h
  have := congrFun (h Nat.pred Nat.succ (funext fun n => rfl)) 0
  exact absurd this (by decide)
