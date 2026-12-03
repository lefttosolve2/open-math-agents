import OMAStatements.S_mo_417927

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x0 B hB hnonneg hmax hg hlap hpde x
  have hx0_le : f x0 ≤ B := by
    by_cases hf0 : f x0 = 0
    · linarith
    · have hpos : 0 < f x0 := lt_of_le_of_ne (hnonneg x0) (Ne.symm hf0)
      nlinarith
  linarith [hmax x]
