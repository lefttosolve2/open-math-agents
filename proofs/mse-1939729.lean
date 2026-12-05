import OMAStatements.S_mse_1939729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1939729.main := by
  intro n
  have h := Nat.sum_range_choose (n + 1)
  rw [Finset.sum_range_succ'] at h
  simpa using h
