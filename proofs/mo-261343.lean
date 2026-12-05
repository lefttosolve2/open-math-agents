import OMAStatements.S_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  have hp : 0 < |a₁| := abs_pos.mpr ha
  have hroot : a₁ * (-a₀ / a₁) + a₀ = 0 := by field_simp; ring
  have habs : |-a₀ / a₁| = |a₀| / |a₁| := by simp [abs_div]
  constructor
  · rintro ⟨x, hx, he⟩
    have hxroot : x = -a₀ / a₁ := by apply (eq_div_iff ha).2; nlinarith
    rw [hxroot, habs] at hx
    exact (div_lt_iff₀ hp).mp hx
  · intro h
    refine ⟨-a₀ / a₁, ?_, hroot⟩
    rw [habs]
    exact (div_lt_iff₀ hp).mpr h