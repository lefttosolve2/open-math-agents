import OMAStatements.S_mo_417927

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB hnonneg hmax hg hlap hpde x
  have h := hnonneg x₀
  have hmul : g x₀ * f x₀ ≤ B * f x₀ := mul_le_mul_of_nonneg_right hg h
  by_cases hz : f x₀ = 0
  · linarith [hmax x]
  · have hp : 0 < f x₀ := lt_of_le_of_ne h (Ne.symm hz)
    have hbound : f x₀ ≤ B := by nlinarith
    exact (hmax x).trans hbound