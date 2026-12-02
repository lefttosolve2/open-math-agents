import OMAStatements.S_mse_2448601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2448601.main := by
  intro a b c d ha hb hc hd
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a * d - b * c)]
