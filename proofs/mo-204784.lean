import OMAStatements.S_mo_204784

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨le_add_of_nonneg_left (Complex.normSq_nonneg (q₁ - z)), ?_⟩
  constructor
  · intro h
    have hz : Complex.normSq (q₁ - z) = 0 :=
      add_right_cancel (h.trans (zero_add _).symm)
    exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)).symm
  · rintro rfl
    simp [Complex.normSq_zero]
