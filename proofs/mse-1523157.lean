import OMAStatements.S_mse_1523157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1523157.main := by
  intro a b x y ha hb hx hy h
  have h2 : (a * x + b * y) ^ 2 = 1 := by
    rw [h]
    norm_num
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  first
    | (rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (a * y - b * x)])
    | (rw [div_le_iff hpos]; nlinarith [sq_nonneg (a * y - b * x)])
