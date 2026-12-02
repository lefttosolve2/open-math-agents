import OMAStatements.S_mse_66625
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_66625.main := by
  intro a b c
  exact Nat.gcd_assoc a b c
