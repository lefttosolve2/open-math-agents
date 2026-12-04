import OMAStatements.S_mse_3640239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3640239.main := by
  intro x x₀ x₁ h0 h1
  have hm := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (2 * x - x₀ - x₁)]
  · nlinarith [sq_nonneg (x₁ - x₀)]
