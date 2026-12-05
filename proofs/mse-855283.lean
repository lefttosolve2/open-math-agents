import OMAStatements.S_mse_855283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_855283.main := by
  intro a b c ha hb hc
  have h1 : b + c ≠ 0 := by positivity
  have h2 : a + c ≠ 0 := by positivity
  have h3 : a + b ≠ 0 := by positivity
  have e : a / (b + c) + b / (a + c) + c / (a + b) - 3 / 2 = ((a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a)) / (2 * ((a + b) * (b + c) * (c + a))) := by
    field_simp
    ring
  have h : 0 ≤ ((a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a)) / (2 * ((a + b) * (b + c) * (c + a))) := by positivity
  linarith
