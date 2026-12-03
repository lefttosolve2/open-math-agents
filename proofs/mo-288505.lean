import OMAStatements.S_mo_288505
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  have key : ∑ x : K, ∑ y : K, x ^ m * y ^ n = (∑ x : K, x ^ m) * (∑ y : K, y ^ n) := by
    rw [Finset.sum_mul_sum]
  rw [key]
  rcases lt_or_ge m (Fintype.card K - 1) with hm | hm
  · rw [FiniteField.sum_pow_lt_card_sub_one K m hm, zero_mul]
  · have hn : n < Fintype.card K - 1 := by
      rcases min_lt_iff.mp h with h1 | h1
      · omega
      · exact h1
    rw [FiniteField.sum_pow_lt_card_sub_one K n hn, mul_zero]
