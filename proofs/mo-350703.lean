import OMAStatements.S_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add] at h10 h01
  have hsum : a*d + b*c = 1 := by linear_combination h11 - h10 - h01
  rcases mul_eq_zero.mp h10 with ha | hc
  · right
    have hbc : b * c = 1 := by rw [ha] at hsum; linarith
    have hb : b ≠ 0 := by rintro rfl; simp at hbc
    rcases mul_eq_zero.mp h01 with hb0 | hd
    · exact absurd hb0 hb
    · exact ⟨ha, hd, hbc⟩
  · left
    have had : a * d = 1 := by rw [hc] at hsum; linarith
    have hd : d ≠ 0 := by rintro rfl; simp at had
    rcases mul_eq_zero.mp h01 with hb | hd0
    · exact ⟨hb, hc, had⟩
    · exact absurd hd0 hd
