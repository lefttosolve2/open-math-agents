import OMAStatements.S_mse_2679614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2679614.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((n : ℚ) + 4) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 5) ≠ 0 := by positivity
    have h3 : ((n : ℚ) + 1 + 4) ≠ 0 := by positivity
    field_simp <;> ring
