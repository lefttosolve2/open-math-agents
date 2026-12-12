import OMAStatements.S_mse_2167773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2167773.main := by
  intro n a b c hn h
  rw [Nat.gcd_comm]
  exact Nat.ModEq.cancel_left_div_gcd hn h
