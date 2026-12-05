import OMAStatements.S_mse_2423164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2423164.main := by
  intro a b c ha hb hc habc hab hbc
  have h1 : 1 ≤ a * c * c := by
    have := mul_le_mul_of_nonneg_left hbc (le_of_lt (mul_pos ha hc))
    nlinarith
  have key : 3 * c < (a + 1) * (c + 1) * c := by nlinarith [sq_nonneg (c - 1), mul_pos ha hc]
  exact lt_of_mul_lt_mul_right key hc.le
