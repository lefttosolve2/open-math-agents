import OMAStatements.S_mse_1309677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1309677.main := by
  intro a b c ha hb hc
  have ha' : a ≠ 0 := ha.ne'
  have hb' : b ≠ 0 := hb.ne'
  have hc' : c ≠ 0 := hc.ne'
  have e : a * b / c + b * c / a + a * c / b - (a + b + c) = ((a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2) / (2 * a * b * c) := by
    field_simp
    ring
  have h : 0 ≤ ((a * b - b * c) ^ 2 + (b * c - c * a) ^ 2 + (c * a - a * b) ^ 2) / (2 * a * b * c) := by positivity
  linarith
