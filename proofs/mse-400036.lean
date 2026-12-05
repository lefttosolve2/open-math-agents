import OMAStatements.S_mse_400036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_400036.main := by
  intro a b c ha hb hc
  have hg := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3) (p₁ := a + b) (p₂ := b + c) (p₃ := c + a)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by positivity) (by norm_num)
  have hm : ((a + b) * (b + c) * (c + a)) ^ ((1 : ℝ) / 3) = (a + b) ^ ((1 : ℝ) / 3) * (b + c) ^ ((1 : ℝ) / 3) * (c + a) ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have hG : 0 < ((a + b) * (b + c) * (c + a)) ^ ((1 : ℝ) / 3) := by positivity
  have hle : ((a + b) * (b + c) * (c + a)) ^ ((1 : ℝ) / 3) ≤ 2 * (a + b + c) / 3 := by
    rw [hm]
    linarith
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) hG]
  linarith
