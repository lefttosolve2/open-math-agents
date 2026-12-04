import OMAStatements.S_mse_1927992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1927992.main := by
  intro a b c ha1 ha2 hb1 hb2 hc1 hc2
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have h1 : 0 ≤ a * b - c := by nlinarith
  have h2 : 0 ≤ a * c - b := by nlinarith
  have h3 : 0 ≤ b * c - a := by nlinarith
  have key : a * b / c + a * c / b + b * c / a - (a ^ 2 + b ^ 2 + c ^ 2 - a * b * c + 1) = (a * b - c) * (a * c - b) * (b * c - a) / (a * b * c) := by
    field_simp
    ring
  have hk : 0 ≤ (a * b - c) * (a * c - b) * (b * c - a) / (a * b * c) := div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (by positivity)
  linarith
