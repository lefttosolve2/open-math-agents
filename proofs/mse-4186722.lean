import OMAStatements.S_mse_4186722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4186722.main := by
  intro a b c hab hbc hc hs
  have hb : 0 ≤ b := le_trans hc hbc
  have hs0 : 0 ≤ a + b + c := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hab) hb, mul_nonneg (sub_nonneg.2 hbc) hc,
    mul_nonneg (sub_nonneg.2 (le_trans hbc hab)) hc, mul_le_mul hs hs hs0 zero_le_one]
