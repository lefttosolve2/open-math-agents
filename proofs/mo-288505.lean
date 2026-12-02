import OMAStatements.S_mo_288505

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  simp only [← mul_sum, ← sum_mul]
  rcases min_lt_iff.mp h with hm | hn
  · rw [FiniteField.sum_pow_lt_card_sub_one K m hm, zero_mul]
  · rw [FiniteField.sum_pow_lt_card_sub_one K n hn, mul_zero]
