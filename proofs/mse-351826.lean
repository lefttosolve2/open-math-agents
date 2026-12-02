import OMAStatements.S_mse_351826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_351826.main := by
  intro a b c hab
  exact (Nat.Coprime.gcd_mul_left_cancel_right c hab.symm).symm
