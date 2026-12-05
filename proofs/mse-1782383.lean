import OMAStatements.S_mse_1782383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1782383.main := by
  intro n
  have h := Nat.sum_range_choose n
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right] at h
  omega
