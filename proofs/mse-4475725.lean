import OMAStatements.S_mse_4475725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4475725.main := by
  intro a b c ha hab hbc hb
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hu : 0 ≤ b / c := by positivity
  have hv : 0 ≤ a / b := by positivity
  constructor
  · have e : a / c = (b / c) * (a / b) := by field_simp
    have h : (b / c) * (a / b) ≤ ((b / c + a / b) / 2) ^ 2 := by nlinarith [sq_nonneg (b / c - a / b)]
    have h2 := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [e]
    linarith
  · have key : 1 + a / c - (b / c + a / b) = (c - b) * (b - a) / (b * c) := by
      field_simp
      ring
    have : 0 ≤ (c - b) * (b - a) / (b * c) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hb hc).le
    linarith
