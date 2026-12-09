import OMAStatements.S_mo_513707
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hab : a = b := neg_add_eq_zero.1 h₁
  subst hab
  have hc : c = a := by
    have : c - a = 0 := by rw [← h₇]; abel
    exact sub_eq_zero.1 this
  subst hc
  have ha : c = 0 := by
    calc c = (2:ℤ) • c - (3:ℤ) • c + (2:ℤ) • c := by abel
      _ = 0 := h₆
  subst ha
  refine ⟨rfl, rfl, rfl, ?_⟩
  simpa using h₂
