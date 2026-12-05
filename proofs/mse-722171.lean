import OMAStatements.S_mse_722171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_722171.main := by
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : (0 : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) + n := by positivity
  have h1 : Real.sqrt ((n : ℝ) ^ 2 + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2 + 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  apply one_div_lt_one_div_of_lt h0
  linarith
