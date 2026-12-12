import OMAStatements.S_mse_2595966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2595966.main := by
  intro a b ha hb
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]
