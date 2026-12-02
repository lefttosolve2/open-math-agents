import OMAStatements.S_mse_7136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_7136.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    ring
