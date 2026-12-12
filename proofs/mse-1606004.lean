import OMAStatements.S_mse_1606004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1606004.main := by
  intro a b c ha0 ha1 hb0 hb1 hc0 hc1
  have h1 : Real.sqrt (a * b * c) < Real.sqrt (b * c) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos (sub_pos.2 ha1) (mul_pos hb0 hc0)])
  have h2 : Real.sqrt ((1 - a) * (1 - b) * (1 - c)) ≤ Real.sqrt ((1 - b) * (1 - c)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_pos ha0 (mul_pos (sub_pos.2 hb1) (sub_pos.2 hc1))])
  have h3 : Real.sqrt (b * c) ≤ (b + c) / 2 := by
    calc Real.sqrt (b * c) ≤ Real.sqrt (((b + c) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (b - c)])
      _ = (b + c) / 2 := Real.sqrt_sq (by linarith)
  have h4 : Real.sqrt ((1 - b) * (1 - c)) ≤ ((1 - b) + (1 - c)) / 2 := by
    calc Real.sqrt ((1 - b) * (1 - c)) ≤ Real.sqrt ((((1 - b) + (1 - c)) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (b - c)])
      _ = ((1 - b) + (1 - c)) / 2 := Real.sqrt_sq (by linarith)
  linarith
