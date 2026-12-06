import OMAStatements.S_mse_2284350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2284350.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e : (4 * ((n : ℚ) + 1) - 3) = 4 * (n : ℚ) + 1 := by ring
    rw [e]
    push_cast
    have h1 : (4 * (n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (4 * ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
    field_simp
    ring
