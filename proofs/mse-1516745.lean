import OMAStatements.S_mse_1516745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1516745.main := by
  intro a b h
  simp only at h
  have e : (a - b) * (a ^ 2 + a * b + b ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1
  · linarith
  · exfalso
    nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
