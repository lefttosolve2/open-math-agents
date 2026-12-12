import OMAStatements.S_mse_213356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_213356.main := by
  intro m a s k hk hg
  subst hk
  exact Nat.Coprime.orderOf_pow (Nat.Coprime.symm hg)
