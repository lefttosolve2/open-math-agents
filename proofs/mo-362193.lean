import OMAStatements.S_mo_362193

open OMA.S_mo_362193


theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  constructor
  · intro p hp hprime hmod
    have hb3 : (∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2) ↔
        ∃ x < 23, ∃ y < 5, p = x ^ 2 + 27 * y ^ 2 := by
      constructor
      · rintro ⟨x, y, h⟩
        refine ⟨x, ?_, y, ?_, h⟩
        · nlinarith [sq_nonneg x]
        · nlinarith [sq_nonneg y]
      · rintro ⟨x, hx, y, hy, h⟩
        exact ⟨x, y, h⟩
    interval_cases p <;> try norm_num at hprime
    all_goals try norm_num at hmod
    all_goals rw [hb3]
    all_goals decide
  · intro p hp hprime hmod
    have hb4 : (∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2) ↔
        ∃ x < 23, ∃ y < 3, p = x ^ 2 + 64 * y ^ 2 := by
      constructor
      · rintro ⟨x, y, h⟩
        refine ⟨x, ?_, y, ?_, h⟩
        · nlinarith [sq_nonneg x]
        · nlinarith [sq_nonneg y]
      · rintro ⟨x, hx, y, hy, h⟩
        exact ⟨x, y, h⟩
    interval_cases p <;> try norm_num at hprime
    all_goals try norm_num at hmod
    all_goals rw [hb4]
    all_goals decide
