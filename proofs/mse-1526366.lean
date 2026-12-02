import OMAStatements.S_mse_1526366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1526366.main := by
  intro n
  exact Nat.pow_le_pow_left (Nat.le_succ n) n
