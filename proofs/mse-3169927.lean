import OMAStatements.S_mse_3169927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3169927.main := by
  intro a b x y ha ha1 hb h1 h2
  have l1 := congrArg Real.log h1
  rw [Real.log_rpow ha, Real.log_rpow hb] at l1
  have l2 := congrArg Real.log h2
  rw [Real.log_rpow ha, Real.log_rpow hb] at l2
  have hL : Real.log a ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h' | h' | h'
    · linarith
    · exact ha1 h'
    · linarith
  have key : Real.log a * ((2 * x - 1) * (2 * y - 2) - (3 * x - 1) * (1 - 3 * y)) = 0 := by
    linear_combination (2 * y - 2) * l1 - (1 - 3 * y) * l2
  have h3 := (mul_eq_zero.mp key).resolve_left hL
  linear_combination h3
