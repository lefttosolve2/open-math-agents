import OMAStatements.S_mse_1917889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1917889.main := by
  intro x y
  have hc : |x + y| ≤ |x| + |y| := by first | exact abs_add_le x y | exact abs_add x y
  have ha := abs_nonneg x
  have hb := abs_nonneg y
  have hcn := abs_nonneg (x + y)
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) hcn, mul_nonneg ha hcn, mul_nonneg hb hcn]
