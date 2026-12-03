import OMAStatements.S_mo_288505

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  rw [← Finset.sum_mul_sum]
  rcases le_total m n with hmn | hmn
  · rw [min_eq_left hmn] at h
    rw [FiniteField.sum_pow_lt_card_sub_one (K := K) m h, zero_mul]
  · rw [min_eq_right hmn] at h
    rw [FiniteField.sum_pow_lt_card_sub_one (K := K) n h, mul_zero]
