import OMAStatements.S_mse_1587005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1587005.main := by
  intro a b h0 h1 h2
  have hb : 0 ≤ b := by linarith
  constructor
  · nlinarith [mul_nonneg (mul_nonneg h0 hb) (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h2), sq_nonneg (b - 2 * a), mul_nonneg hb (sub_nonneg.2 h2)]
