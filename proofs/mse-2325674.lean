import OMAStatements.S_mse_2325674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2325674.main := by
  intro n
  nlinarith [sq_nonneg ((n : ℤ) - 5)]
