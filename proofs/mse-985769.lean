import OMAStatements.S_mse_985769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_985769.main := by
  intro n
  exact Nat.fib_coprime_fib_succ n
