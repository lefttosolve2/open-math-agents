import OMAStatements.S_mse_49211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_49211.main := by
  intro a b c ha hb hc hne
  have key : 3 * (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) = (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by ring
  have t1 := mul_nonneg (add_pos ha hb).le (sq_nonneg (a - b))
  have t2 := mul_nonneg (add_pos hb hc).le (sq_nonneg (b - c))
  have t3 := mul_nonneg (add_pos hc ha).le (sq_nonneg (c - a))
  by_cases hab : a = b
  · have hbc : b ≠ c := fun h => hne ⟨hab, h⟩
    have hs : 0 < (b - c) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hbc)))
    have := mul_pos (add_pos hb hc) hs
    linarith
  · have hs : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
    have := mul_pos (add_pos ha hb) hs
    linarith
