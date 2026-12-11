import OMAStatements.S_mse_2477145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2477145.main := by
  intro E _ _ x y
  have h := parallelogram_law_with_norm ℝ x y
  nlinarith [h, sq_nonneg (‖x + y‖ - ‖x - y‖)]
