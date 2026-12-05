import OMAStatements.S_mo_204784

namespace OMA.P_mo_204784

theorem solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨by linarith [Complex.normSq_nonneg (q₁ - z)], ?_⟩
  constructor
  · intro h
    have h0 : Complex.normSq (q₁ - z) = 0 := by linarith
    exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)).symm
  · rintro rfl
    simp

end OMA.P_mo_204784

theorem OMA.solution : type_of% @OMA.S_mo_204784.main :=
  OMA.P_mo_204784.solution
