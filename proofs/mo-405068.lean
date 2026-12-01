import OMAStatements.S_mo_405068

theorem OMA.solution : type_of% @OMA.S_mo_405068.main := by
  intro p m _ f g hf
  have hu : IsUnit f := (MvPowerSeries.isUnit_iff_constantCoeff).2 hf
  obtain ⟨u, rfl⟩ := hu
  refine ⟨g * ↑u⁻¹, ?_, ?_⟩
  · simp [mul_assoc]
  · intro q hq
    rw [← hq]; simp [mul_assoc]
