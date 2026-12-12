import OMAStatements.S_mse_166839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_166839.main := by
  intro a b n h
  exact Nat.Coprime.pow n n h
