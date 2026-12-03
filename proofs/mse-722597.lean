import OMAStatements.S_mse_722597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_722597.main := by
  intro a b h
  have hne : a - b ≠ 0 := sub_ne_zero.mpr h
  have h2 : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  nlinarith [h2]
