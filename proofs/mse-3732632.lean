import OMAStatements.S_mse_3732632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3732632.main := by
  intro x hx
  rcases le_or_gt 1 x with h | h
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le h h
  · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ x := Real.rpow_le_rpow_of_exponent_ge hx h.le h.le
