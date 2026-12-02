import OMAStatements.S_mse_490741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_490741.main := by
  intro n m k
  rw [add_comm m n, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
