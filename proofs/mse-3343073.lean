import OMAStatements.S_mse_3343073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3343073.main := by
  intro y
  refine ⟨(-y + Real.sqrt (y ^ 2 + 4)) / 2, ?_⟩
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ y ^ 2 + 4 by positivity)
  linear_combination (1 / 4 : ℝ) * h
