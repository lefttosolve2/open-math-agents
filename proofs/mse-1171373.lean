import OMAStatements.S_mse_1171373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1171373.main := by
  intro a b c ha hb hc hbc hac h
  rw [div_add_div _ _ ha hc, div_eq_div_iff hb (mul_ne_zero ha hc)] at h
  have h2 : 2 * a * c = b * (a + c) := by linear_combination h
  constructor
  · rw [div_eq_div_iff hc (sub_ne_zero.mpr hbc)]
    linear_combination (-1 : ℝ) * h2
  · rw [div_eq_iff hac]
    exact h2
