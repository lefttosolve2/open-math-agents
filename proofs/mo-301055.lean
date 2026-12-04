import OMAStatements.S_mo_301055

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  rintro K _ _ k hcard x ⟨a, rfl⟩
  by_cases ha : a = 0
  · simp [ha]
  have hexponent : 2 * ((k + 1) * 2) = (Fintype.card K - 1) + 2 := by
    omega
  calc
    (((a ^ 2) ^ (k + 1)) ^ 2) = a ^ (2 * ((k + 1) * 2)) := by
      rw [pow_mul a 2, pow_mul (a ^ 2) (k + 1)]
    _ = a ^ 2 := by
      rw [hexponent, pow_add, FiniteField.pow_card_sub_one_eq_one a ha, one_mul]
