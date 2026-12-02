import OMAStatements.S_mse_1031909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1031909.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show n + 1 + 1 = n + 2 from rfl, Nat.factorial_succ (n + 1)]
    push_cast
    have h1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
