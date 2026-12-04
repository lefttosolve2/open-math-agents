import OMAStatements.S_mo_333475

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hs : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨-a / b, hs.symm⟩
