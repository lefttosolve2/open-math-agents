import OMAStatements.S_mse_160633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_160633.main := by
  intro x hx
  rw [← Real.arctan_one, Real.arctan_add (by linarith : (1 : ℝ) * x < 1)]
  congr 1
  ring
