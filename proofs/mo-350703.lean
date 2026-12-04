import OMAStatements.S_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have hac : a * c = 0 := by simpa using h 1 0
  have hbd : b * d = 0 := by simpa using h 0 1
  have hsum : (a + b) * (c + d) = 1 := by simpa using h 1 1
  have hcross : a * d + b * c = 1 := by
    simp only [add_mul] at hsum
    simpa only [mul_add, hac, hbd, zero_add, add_zero] using hsum
  rcases mul_eq_zero.mp hac with ha | hc
  · have hbc : b * c = 1 := by simpa [ha] using hcross
    have hb : b ≠ 0 := by
      intro hb
      simp [hb] at hbc
    exact Or.inr ⟨ha, (mul_eq_zero.mp hbd).resolve_left hb, hbc⟩
  · have had : a * d = 1 := by simpa [hc] using hcross
    have hd : d ≠ 0 := by
      intro hd
      simp [hd] at had
    exact Or.inl ⟨(mul_eq_zero.mp hbd).resolve_right hd, hc, had⟩
