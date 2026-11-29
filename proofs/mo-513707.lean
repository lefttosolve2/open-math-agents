import OMAStatements.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = a := calc
    b = a+(-a+b) := by abel
    _ = a := by rw [h₁,add_zero]
  have hc : c = a := calc
    c = a+(a-(2:ℤ) • a+c) := by abel
    _ = a := by rw [hb] at h₇; rw [h₇, add_zero]
  rw [hb,hc] at h₆
  have ha : a = 0 := calc
    a = (2:ℤ) • a-(3:ℤ) • a+(2:ℤ) • a := by abel
    _ = 0 := h₆
  have hb₀ := hb.trans ha
  have hc₀ := hc.trans ha
  exact ⟨ha,hb₀,hc₀,by simpa [hb₀,hc₀] using h₂⟩