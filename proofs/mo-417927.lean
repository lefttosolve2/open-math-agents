import OMAStatements.S_mo_417927

namespace OMA.P_mo_417927

theorem solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB hnonneg hmax hg hlap hpde x
  have hfx₀ : f x₀ ≤ B := by
    by_cases h0 : f x₀ = 0
    · linarith
    · have hpos : 0 < f x₀ := lt_of_le_of_ne (hnonneg x₀) (Ne.symm h0)
      have hsq : (f x₀) ^ 2 ≤ B * f x₀ := by
        have h1 : (f x₀) ^ 2 ≤ g x₀ * f x₀ := by linarith
        have h2 : g x₀ * f x₀ ≤ B * f x₀ := mul_le_mul_of_nonneg_right hg hpos.le
        linarith
      nlinarith
  exact (hmax x).trans hfx₀

end OMA.P_mo_417927

theorem OMA.solution : type_of% @OMA.S_mo_417927.main :=
  OMA.P_mo_417927.solution
