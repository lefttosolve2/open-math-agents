import OMAStatements.S_mse_27719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_27719.main := by
  intro a _
  exact Nat.gcd_zero_left a
