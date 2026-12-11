import OMAStatements.S_mse_679544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_679544.main := by
  intro a b c ha hb hc
  have key : a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4 := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2),
      sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have e : a ^ 3 / (b * c) + b ^ 3 / (c * a) + c ^ 3 / (a * b) = (a ^ 4 + b ^ 4 + c ^ 4) / (a * b * c) := by
    first | (field_simp; ring) | field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith [key]
