import OMAStatements.S_mse_2317332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2317332.main := by
  intro a b c
  exact Nat.coprime_mul_iff_left.symm
