import OMAStatements.S_mse_1017668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1017668.main := by
  intro n x
  rw [show ((n : ℝ) + 2) * x = ((n : ℝ) + 1) * x + x by ring, show (n : ℝ) * x = ((n : ℝ) + 1) * x - x by ring, Real.cos_add, Real.cos_sub]
  ring
