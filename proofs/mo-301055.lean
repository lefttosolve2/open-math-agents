import OMAStatements.S_mo_301055

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hcard x hx
  rcases hx with ⟨a, rfl⟩
  by_cases ha : a = 0
  · subst ha
    simp [zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : k + 1 ≠ 0)]
  · have hpow : a ^ (4 * k + 2) = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one a ha
      rw [hcard] at h
      simpa [show 4 * k + 3 - 1 = 4 * k + 2 by omega] using h
    calc
      ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 2 + 2) := by
        rw [← pow_mul, ← pow_mul]
        congr 1; omega
      _ = a ^ (4 * k + 2) * a ^ 2 := pow_add a (4 * k + 2) 2
      _ = a ^ 2 := by rw [hpow, one_mul]
