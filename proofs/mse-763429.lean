import OMAStatements.S_mse_763429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_763429.main := by
  intro a b x y ha hb hx hy hax hbx hay hby
  have h1 : (a * x) * (b * y) ≤ 100 * 50 := mul_le_mul hax hby (by positivity) (by norm_num)
  have h2 : (b * x) * (a * y) ≤ 5000 := by nlinarith [h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hbx) (sub_nonneg.2 hay), h2]
