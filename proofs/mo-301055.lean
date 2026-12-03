import OMAStatements.S_mo_301055

namespace OMA.P_mo_301055

theorem solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hcard x hx
  rcases hx with ⟨a, rfl⟩
  by_cases ha : a = 0
  · subst ha
    simp
  · have hpow : a ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
    rw [hcard] at hpow
    have h42 : a ^ (4 * k + 2) = 1 := by simpa using hpow
    calc ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 2) * a ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ = a ^ 2 := by rw [h42, one_mul]

end OMA.P_mo_301055

theorem OMA.solution : type_of% @OMA.S_mo_301055.main :=
  OMA.P_mo_301055.solution
