import OMAStatements.S_mse_512924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_512924.main := by
  intro a b h
  exact Nat.Coprime.pow 2 2 h
