import OMAStatements.S_mo_204784

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨by linarith [Complex.normSq_nonneg (q₁ - z)], ?_⟩
  constructor
  · intro h
    have h0 : Complex.normSq (q₁ - z) = 0 := by linarith
    have hsub : q₁ - z = 0 := Complex.normSq_eq_zero.mp h0
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    simp
