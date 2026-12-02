import OMAStatements.S_mse_1599990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1599990.main := by
  intro x y z a b c ha hb hc
  rw [div_add_div _ _ ha.ne' hb.ne', div_add_div _ _ (by positivity) hc.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hc.le (sq_nonneg (x * b - y * a)), mul_nonneg ha.le (sq_nonneg (y * c - z * b)),
    mul_nonneg hb.le (sq_nonneg (x * c - z * a)), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc,
    mul_pos (mul_pos ha hb) hc]
