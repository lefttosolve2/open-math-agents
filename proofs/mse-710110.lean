import OMAStatements.S_mse_710110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_710110.main := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ (m + 1)]
    nlinarith [ih]
