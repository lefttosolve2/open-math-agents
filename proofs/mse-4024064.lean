import OMAStatements.S_mse_4024064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4024064.main := by
  intro a b
  rintro ⟨h1, h2⟩
  nlinarith [sq_nonneg (2 * a - 5), sq_nonneg (2 * b - 6)]
