import OMAStatements.S_mo_333475

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    simp at h
    exact_mod_cast h
  · exfalso
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    have hs : Real.sqrt 2 = ((-a/b : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨-a / b, hs.symm⟩
