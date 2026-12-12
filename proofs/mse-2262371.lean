import OMAStatements.S_mse_2262371
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2262371.main := by
  intro a b c ha hb hc
  rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity)]
  first
    | rw [div_le_div_iff₀ (by positivity) (by positivity)]
    | rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b)),
    mul_nonneg ha.le (sq_nonneg (a - b)), mul_nonneg ha.le (sq_nonneg (a - c)), mul_nonneg hb.le (sq_nonneg (b - a)),
    mul_nonneg hb.le (sq_nonneg (b - c)), mul_nonneg hc.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (c - b)),
    mul_pos (mul_pos ha hb) hc]
