import OMAStatements.S_mse_1227769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1227769.main := by
  intro a x ha hx h
  have h2 : x ^ 2 = a := by
    have h0 : x * (x ^ 2 - a) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact absurd h3 hx.ne'
    · linarith
  rw [← h2, Real.sqrt_sq hx.le]
