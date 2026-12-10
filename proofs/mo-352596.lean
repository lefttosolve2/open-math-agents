import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have hx := h (Real.pi / 2)
    have hsin : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
    have hsin2 : Real.sin (2 * (Real.pi / 2)) = 0 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    have hcos2 : Real.cos (2 * (Real.pi / 2)) = -1 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    simp [hsin, hcos, hsin2, hcos2] at hx
    rcases hx with hb | ha
    · right; linarith
    · left; exact ha
  · rintro (rfl | rfl)
    · intro x
      ring
    · intro x
      ring
