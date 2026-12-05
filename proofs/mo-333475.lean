import OMAStatements.S_mo_333475

namespace OMA.P_mo_333475

open OMA.S_mo_333475

theorem solution : ∀ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have hb : b = 0 := by
    by_contra hb0
    have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
    have hsqrt : Real.sqrt 2 = ↑(-a / b) := by
      push_cast
      field_simp [hbr]
      linarith
    exact irrational_sqrt_two ⟨-a / b, hsqrt.symm⟩
  subst hb
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

end OMA.P_mo_333475

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := OMA.P_mo_333475.solution
