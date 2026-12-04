import OMAStatements.S_mse_3333007
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3333007.main := by
  constructor
  · exact ⟨14 / 13, 23 / 13, by norm_num, by norm_num⟩
  · rintro s ⟨x, y, h, rfl⟩
    nlinarith [sq_nonneg (2 * x - 1 - 15 / 13), sq_nonneg (y + 1 - 36 / 13)]
