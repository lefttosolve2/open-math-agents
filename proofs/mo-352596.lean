import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have hp := h (Real.pi/2)
    have hpi : 2*(Real.pi/2)=Real.pi := by ring
    rw [hpi] at hp
    simp at hp
    rcases hp with hb | ha
    · right; linarith
    · exact Or.inl ha
  · rintro (rfl | rfl) x <;> ring