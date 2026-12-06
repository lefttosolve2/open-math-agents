import OMAStatements.S_mse_42822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_42822.main := by
  rintro a b c d ⟨x, h1, h2⟩
  have key : (a * c - b ^ 2) * x ^ 2 = b * d - c ^ 2 := by
    linear_combination (c + b * x) * h2 - b * h1
  rw [← key]
  nlinarith [sq_nonneg ((a * c - b ^ 2) * x)]
