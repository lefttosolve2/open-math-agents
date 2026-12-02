import OMAStatements.S_mo_288505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  have hfac : ∑ x : K, ∑ y : K, x ^ m * y ^ n = (∑ x : K, x ^ m) * (∑ y : K, y ^ n) := by
    rw [Finset.sum_mul_sum]
  rw [hfac]
  rcases min_lt_iff.mp h with h1 | h1
  · rw [FiniteField.sum_pow_lt_card_sub_one K m h1, zero_mul]
  · rw [FiniteField.sum_pow_lt_card_sub_one K n h1, mul_zero]
