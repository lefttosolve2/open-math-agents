import OMAStatements.S_mse_2075793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2075793.main := by
  intro a b ha hb
  have hm : a / b * (b / a) = 1 := by field_simp
  have e : a ^ 2 / b ^ 2 + b ^ 2 / a ^ 2 = (a / b) ^ 2 + (b / a) ^ 2 := by rw [div_pow, div_pow]
  nlinarith [sq_nonneg (a / b + b / a - 1), hm, e]
