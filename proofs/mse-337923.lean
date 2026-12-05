import OMAStatements.S_mse_337923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_337923.main := by
  intro R M n
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
