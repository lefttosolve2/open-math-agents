import OMAStatements.S_mse_1155955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1155955.main := by
  intro a b c ha hb hc h1 h2 h3
  have hx : 0 < b + c - a := by linarith
  have hy : 0 < c + a - b := by linarith
  have hz : 0 < a + b - c := by linarith
  rw [ge_iff_le, div_add_div _ _ hx.ne' hy.ne', div_add_div _ _ (by positivity) hz.ne', le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx.le (sq_nonneg ((c + a - b) - (a + b - c))),
    mul_nonneg hy.le (sq_nonneg ((b + c - a) - (a + b - c))),
    mul_nonneg hz.le (sq_nonneg ((b + c - a) - (c + a - b)))]
