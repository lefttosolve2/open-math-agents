import OMAStatements.S_mse_1341175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1341175.main := by
  intro a b c ha hb hc hne h
  have e1 : (b - c) / a * a = b - c := div_mul_cancel₀ _ ha
  have e2 : (a + c) / b * b = a + c := div_mul_cancel₀ _ hb
  have e3 : (a - b) / c * c = a - b := div_mul_cancel₀ _ hc
  have h2 : (a - b + c) * (a * b + a * c - b * c) = 0 := by
    linear_combination (a * b * c) * h - b * c * e1 - a * c * e2 - a * b * e3
  have h3 : a * b + a * c - b * c = 0 := (mul_eq_zero.mp h2).resolve_left hne
  rw [div_add_div _ _ hb hc, div_eq_div_iff ha (mul_ne_zero hb hc)]
  linear_combination (-1 : ℝ) * h3
