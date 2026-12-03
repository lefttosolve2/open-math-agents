import OMAStatements.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = a := by
    exact (neg_add_eq_zero.mp h₁).symm
  subst hb
  have hc : c = b := by
    have : c = b := by
      have h := h₇
      rw [two_zsmul] at h
      have : b - (b + b) + c = c - b := by abel
      rw [this, sub_eq_zero] at h
      exact h
    exact this
  subst hc
  have ha : c = 0 := by
    have h := h₆
    have : (2:ℤ) • c - (3:ℤ) • c + (2:ℤ) • c = c := by
      abel
    rw [this] at h
    exact h
  subst ha
  refine ⟨rfl, rfl, rfl, ?_⟩
  simpa using h₂
