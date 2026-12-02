import OMAStatements.S_mse_3426740
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3426740.main := by
  intro a b c ha hb hc
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hc' : c ≠ 0 := hc.ne'
  have habc : 0 < a * b * c := by positivity
  have e : a ^ 3 / (b * c) + b ^ 3 / (a * c) + c ^ 3 / (a * b) - (a + b + c) = (a ^ 4 + b ^ 4 + c ^ 4 - a * b * c * (a + b + c)) / (a * b * c) := by
    first | (field_simp; ring) | field_simp
  have hn : 0 ≤ a ^ 4 + b ^ 4 + c ^ 4 - a * b * c * (a + b + c) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2), sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hnn : 0 ≤ (a ^ 4 + b ^ 4 + c ^ 4 - a * b * c * (a + b + c)) / (a * b * c) := div_nonneg hn habc.le
  linarith
