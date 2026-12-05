import OMAStatements.S_mse_885821
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_885821.main := by
  intro G _ p s h
  have h1 : p * (s * p * s) = p * (p * s * s) := by
    calc p * (s * p * s) = (p * s) ^ 2 := by simp only [sq, mul_assoc]
      _ = p ^ 2 * s ^ 2 := h
      _ = p * (p * s * s) := by simp only [sq, mul_assoc]
  have h2 := mul_left_cancel h1
  have h3 := mul_right_cancel h2
  exact h3.symm
