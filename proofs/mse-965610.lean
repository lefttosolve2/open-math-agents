import OMAStatements.S_mse_965610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_965610.main := by
  intro n hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_assoc, ← Real.sqrt_mul h0]
  have hlt : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) < (n : ℝ) + 1 / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith
